import OMAStatements.S_mo_155947

namespace OMA.P_mo_155947

open OMA.S_mo_155947

local instance intCommRing : CommRing Int where
  add := Int.add
  add_assoc := Int.add_assoc
  zero := 0
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  nsmul := fun n a => (n : Int) * a
  nsmul_zero := fun a => Int.zero_mul a
  nsmul_succ := fun n a => by
    change ((n + 1 : Nat) : Int) * a = (n : Int) * a + a
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
  neg := Int.neg
  zsmul := fun n a => n * a
  zsmul_zero' := fun a => Int.zero_mul a
  zsmul_succ' := fun n a => by
    change ((n.succ : Nat) : Int) * a = (n : Int) * a + a
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
  zsmul_neg' := fun n a => by
    change Int.negSucc n * a = -(((n.succ : Nat) : Int) * a)
    rw [Int.negSucc_eq, Int.neg_mul, Int.natCast_succ]
  neg_add_cancel := Int.add_left_neg
  add_comm := Int.add_comm
  mul := Int.mul
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  mul_assoc := Int.mul_assoc
  one := 1
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  npow := fun n a => a ^ n
  npow_zero := Int.pow_zero
  npow_succ := fun n x => Int.pow_succ x n



-- ============================================================================
-- Section 1: Ring Casts, Finite Sums, Finite Products, and List Sums
-- ============================================================================

section RingHelpers

private theorem natCast_zero_eq {R : Type} [CommRing R] : ((0 : Nat) : R) = 0 :=
  AddMonoidWithOne.natCast_zero

private theorem natCast_succ_eq {R : Type} [CommRing R] (n : Nat) :
    ((n + 1 : Nat) : R) = (n : R) + 1 :=
  AddMonoidWithOne.natCast_succ n

private theorem natCast_one_eq {R : Type} [CommRing R] : ((1 : Nat) : R) = 1 := by
  rw [natCast_succ_eq 0, natCast_zero_eq, zero_add]

private theorem natCast_add_eq {R : Type} [CommRing R] (m n : Nat) :
    ((m + n : Nat) : R) = (m : R) + (n : R) := by
  induction n with
  | zero => rw [Nat.add_zero, natCast_zero_eq, add_zero]
  | succ n ih => rw [Nat.add_succ, natCast_succ_eq, natCast_succ_eq, ih, add_assoc]

private theorem natCast_mul_eq {R : Type} [CommRing R] (m n : Nat) :
    ((m * n : Nat) : R) = (m : R) * (n : R) := by
  induction n with
  | zero => rw [Nat.mul_zero, natCast_zero_eq, mul_zero]
  | succ n ih => rw [Nat.mul_succ, natCast_add_eq, natCast_succ_eq, ih, mul_add, mul_one]

private theorem intCast_ofNat_eq {R : Type} [CommRing R] (n : Nat) :
    ((Int.ofNat n : Int) : R) = (n : R) :=
  AddGroupWithOne.intCast_ofNat n

private theorem intCast_natCast_eq {R : Type} [CommRing R] (n : Nat) :
    ((n : Int) : R) = (n : R) :=
  AddGroupWithOne.intCast_ofNat n

private theorem intCast_negSucc_eq {R : Type} [CommRing R] (n : Nat) :
    ((Int.negSucc n : Int) : R) = -((n + 1 : Nat) : R) :=
  AddGroupWithOne.intCast_negSucc n

private theorem intCast_zero_eq {R : Type} [CommRing R] : ((0 : Int) : R) = 0 :=
  (intCast_ofNat_eq 0).trans natCast_zero_eq

private theorem intCast_one_eq {R : Type} [CommRing R] : ((1 : Int) : R) = 1 :=
  (intCast_ofNat_eq 1).trans natCast_one_eq

private theorem neg_add_eq {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
            rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _

private theorem neg_zero_eq {R : Type} [CommRing R] : -(0 : R) = 0 := by
  calc -(0 : R) = -(0 : R) + 0 := (add_zero _).symm
    _ = 0 := neg_add_cancel 0

private theorem neg_neg_eq {R : Type} [CommRing R] (a : R) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [neg_add_cancel]
    _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add a

private theorem neg_mul_eq {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← add_mul, add_neg_cancel, zero_mul]
  calc (-a) * b = 0 + (-a) * b := (zero_add _).symm
    _ = (-(a * b) + a * b) + (-a) * b := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + (-a) * b) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

private theorem mul_neg_eq {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul_eq, mul_comm]

private theorem intCast_neg_eq {R : Type} [CommRing R] (z : Int) : ((-z : Int) : R) = -(z : R) := by
  cases z with
  | ofNat n =>
      cases n with
      | zero =>
          change ((Int.ofNat 0 : Int) : R) = -((Int.ofNat 0 : Int) : R)
          rw [intCast_ofNat_eq, natCast_zero_eq, neg_zero_eq]
      | succ n =>
          change ((Int.negSucc n : Int) : R) = -((Int.ofNat (n + 1) : Int) : R)
          rw [intCast_negSucc_eq, intCast_ofNat_eq]
  | negSucc n =>
      change ((Int.ofNat (n + 1) : Int) : R) = -((Int.negSucc n : Int) : R)
      rw [intCast_ofNat_eq, intCast_negSucc_eq, neg_neg_eq]

private theorem sub_nat_cast_eq {R : Type} [CommRing R] (m n : Nat) :
    (((m : Int) + -(n : Int) : Int) : R) = (m : R) + -(n : R) := by
  by_cases h : n ≤ m
  · have h1 : (m : Int) + -(n : Int) = ((m - n : Nat) : Int) := by omega
    rw [h1, intCast_natCast_eq]
    have h2 : (m - n) + n = m := Nat.sub_add_cancel h
    have h3 : ((m - n : Nat) : R) + (n : R) = (m : R) := by rw [← natCast_add_eq, h2]
    calc ((m - n : Nat) : R) = ((m - n : Nat) : R) + 0 := (add_zero _).symm
      _ = ((m - n : Nat) : R) + ((n : R) + -(n : R)) := by rw [add_neg_cancel]
      _ = (((m - n : Nat) : R) + (n : R)) + -(n : R) := (add_assoc _ _ _).symm
      _ = (m : R) + -(n : R) := by rw [h3]
  · have hlt : m < n := Nat.lt_of_not_ge h
    have h1 : (m : Int) + -(n : Int) = Int.negSucc (n - m - 1) := by omega
    rw [h1, intCast_negSucc_eq]
    have h2 : (n - m - 1 + 1) + m = n := by omega
    have h3 : ((n - m - 1 + 1 : Nat) : R) + (m : R) = (n : R) := by rw [← natCast_add_eq, h2]
    calc -((n - m - 1 + 1 : Nat) : R)
        = (m : R) + (-((n - m - 1 + 1 : Nat) : R) + -(m : R)) := by
            rw [add_comm (-((n - m - 1 + 1 : Nat) : R)), ← add_assoc, add_neg_cancel, zero_add]
      _ = (m : R) + -(((n - m - 1 + 1 : Nat) : R) + (m : R)) := by rw [neg_add_eq]
      _ = (m : R) + -(n : R) := by rw [h3]

private theorem intCast_add_eq {R : Type} [CommRing R] (a b : Int) :
    ((a + b : Int) : R) = (a : R) + (b : R) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change ((Int.ofNat (m + n) : Int) : R) = ((Int.ofNat m : Int) : R) + ((Int.ofNat n : Int) : R)
          rw [intCast_ofNat_eq, intCast_ofNat_eq, intCast_ofNat_eq, natCast_add_eq]
      | negSucc n =>
          have h : Int.ofNat m + Int.negSucc n = (m : Int) + -((n + 1 : Nat) : Int) := by
            rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [h, sub_nat_cast_eq, intCast_ofNat_eq, intCast_negSucc_eq]
  | negSucc m =>
      cases b with
      | ofNat n =>
          have h : Int.negSucc m + Int.ofNat n = (n : Int) + -((m + 1 : Nat) : Int) := by
            rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [h, sub_nat_cast_eq, intCast_negSucc_eq, intCast_ofNat_eq, add_comm]
      | negSucc n =>
          have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
            rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
          rw [h, intCast_negSucc_eq, intCast_negSucc_eq, intCast_negSucc_eq]
          have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
          rw [h2, natCast_add_eq, neg_add_eq]

private theorem intCast_mul_eq {R : Type} [CommRing R] (a b : Int) :
    ((a * b : Int) : R) = (a : R) * (b : R) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change ((Int.ofNat (m * n) : Int) : R) = ((Int.ofNat m : Int) : R) * ((Int.ofNat n : Int) : R)
          rw [intCast_ofNat_eq, intCast_ofNat_eq, intCast_ofNat_eq, natCast_mul_eq]
      | negSucc n =>
          have h : Int.ofNat m * Int.negSucc n = -(((m * (n + 1) : Nat) : Int)) := by
            rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
          rw [h, intCast_neg_eq, intCast_natCast_eq, intCast_ofNat_eq, intCast_negSucc_eq,
              natCast_mul_eq, mul_neg_eq]
  | negSucc m =>
      cases b with
      | ofNat n =>
          have h : Int.negSucc m * Int.ofNat n = -((((m + 1) * n : Nat) : Int)) := by
            rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
          rw [h, intCast_neg_eq, intCast_natCast_eq, intCast_negSucc_eq, intCast_ofNat_eq,
              natCast_mul_eq, neg_mul_eq]
      | negSucc n =>
          have h : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
            rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul,
                Int.natCast_add, Int.natCast_add, Int.natCast_one]
          rw [h, intCast_natCast_eq, intCast_negSucc_eq, intCast_negSucc_eq,
              natCast_mul_eq, neg_mul_eq, mul_neg_eq, neg_neg_eq]

-- finSum lemmas
private theorem finSum_congr {R : Type} [CommRing R] {n : Nat} {g₁ g₂ : Nat → R}
    (h : ∀ i, i < n → g₁ i = g₂ i) : finSum n g₁ = finSum n g₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem finSum_zero {R : Type} [CommRing R] (n : Nat) :
    finSum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, add_zero]

private theorem finSum_add {R : Type} [CommRing R] (n : Nat) (g₁ g₂ : Nat → R) :
    finSum n (fun i => g₁ i + g₂ i) = finSum n g₁ + finSum n g₂ := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ n ih =>
      simp only [finSum, ih]
      calc (finSum n g₁ + finSum n g₂) + (g₁ n + g₂ n)
          = finSum n g₁ + (finSum n g₂ + (g₁ n + g₂ n)) := add_assoc _ _ _
        _ = finSum n g₁ + ((g₁ n + finSum n g₂) + g₂ n) := by
            rw [← add_assoc (finSum n g₂), add_comm (finSum n g₂) (g₁ n)]
        _ = (finSum n g₁ + g₁ n) + (finSum n g₂ + g₂ n) := by
            rw [← add_assoc, ← add_assoc, add_assoc (finSum n g₁ + g₁ n)]

private theorem finSum_mul_left {R : Type} [CommRing R] (n : Nat) (c : R) (g : Nat → R) :
    c * finSum n g = finSum n (fun i => c * g i) := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih => simp only [finSum, mul_add, ih]

private theorem finSum_mul_right {R : Type} [CommRing R] (n : Nat) (g : Nat → R) (c : R) :
    finSum n g * c = finSum n (fun i => g i * c) := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ n ih => simp only [finSum, add_mul, ih]

private theorem finSum_eq_single {R : Type} [CommRing R] {n k : Nat} (hk : k < n) (g : Nat → R)
    (h0 : ∀ i, i < n → i ≠ k → g i = 0) : finSum n g = g k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
      simp only [finSum]
      by_cases hkn : k = n
      · subst hkn
        have hzero : finSum k g = 0 := by
          rw [finSum_congr (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
          exact finSum_zero k
        rw [hzero, zero_add]
      · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
        rw [ih hlt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
            h0 n (Nat.lt_succ_self n) (Ne.symm hkn), add_zero]

private theorem finSum_succ_shift {R : Type} [CommRing R] (n : Nat) (g : Nat → R) :
    finSum (n + 1) g = g 0 + finSum n (fun i => g (i + 1)) := by
  induction n with
  | zero => simp only [finSum, zero_add, add_zero]
  | succ n ih =>
      change finSum (n + 1) g + g (n + 1) = g 0 + (finSum n (fun i => g (i + 1)) + g (n + 1))
      rw [ih, add_assoc]

-- Triangular double-sum swap:
-- sum_{i=0}^{n} sum_{j=0}^{n-i} F i j = sum_{k=0}^{n} sum_{i=0}^{k} F i (k - i)
private theorem finSum_triangle {R : Type} [CommRing R] (n : Nat) (F : Nat → Nat → R) :
    finSum (n + 1) (fun i => finSum (n - i + 1) (fun j => F i j)) =
    finSum (n + 1) (fun k => finSum (k + 1) (fun i => F i (k - i))) := by
  induction n with
  | zero => simp only [finSum, Nat.sub_self, zero_add]
  | succ n ih =>
      -- Split LHS last term i = n + 1 and peel off j = n + 1 - i from each inner sum
      change finSum (n + 1) (fun i => finSum (n + 1 - i + 1) (fun j => F i j)) +
          finSum (n + 1 - (n + 1) + 1) (fun j => F (n + 1) j) =
        finSum (n + 1) (fun k => finSum (k + 1) (fun i => F i (k - i))) +
          finSum (n + 2) (fun i => F i (n + 1 - i))
      have hsplit : finSum (n + 1) (fun i => finSum (n + 1 - i + 1) (fun j => F i j)) =
          finSum (n + 1) (fun i => finSum (n - i + 1) (fun j => F i j)) +
          finSum (n + 1) (fun i => F i (n + 1 - i)) := by
        rw [← finSum_add]
        refine finSum_congr (fun i hi => ?_)
        have hsub : n + 1 - i = (n - i) + 1 := by omega
        rw [hsub]
        rfl
      rw [hsplit, ih, add_assoc]
      congr 1
      simp only [Nat.sub_self, finSum, zero_add]

-- Reverse-index sum: sum_{i=0}^{n} g (n - i) = sum_{i=0}^{n} g i
private theorem finSum_rev {R : Type} [CommRing R] (n : Nat) (g : Nat → R) :
    finSum (n + 1) (fun i => g (n - i)) = finSum (n + 1) g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [finSum_succ_shift (n + 1) (fun i => g (n + 1 - i))]
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [ih]
      change g (n + 1) + finSum (n + 1) g = finSum (n + 1) g + g (n + 1)
      exact add_comm _ _

-- finProd lemmas
private theorem finProd_congr {R : Type} [CommRing R] {n : Nat} {g₁ g₂ : Nat → R}
    (h : ∀ i, i < n → g₁ i = g₂ i) : finProd n g₁ = finProd n g₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finProd]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem finProd_one {R : Type} [CommRing R] (n : Nat) :
    finProd n (fun _ => (1 : R)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finProd, ih, mul_one]

private theorem finProd_extend {R : Type} [CommRing R] {n m : Nat} (hnm : n ≤ m) (g : Nat → R)
    (h1 : ∀ i, n ≤ i → i < m → g i = 1) : finProd m g = finProd n g := by
  induction m with
  | zero =>
      have : n = 0 := Nat.eq_zero_of_le_zero hnm
      subst this; rfl
  | succ m ih =>
      by_cases hle : n ≤ m
      · simp only [finProd]
        rw [h1 m hle (Nat.lt_succ_self m), mul_one]
        exact ih hle (fun i hi1 hi2 => h1 i hi1 (Nat.lt_succ_of_lt hi2))
      · have heq : n = m + 1 := by omega
        subst heq; rfl

private theorem finProd_eq_single {R : Type} [CommRing R] {n k : Nat} (hk : k < n) (g : Nat → R)
    (h1 : ∀ i, i < n → i ≠ k → g i = 1) : finProd n g = g k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
      simp only [finProd]
      by_cases hkn : k = n
      · subst hkn
        have hone : finProd k g = 1 := by
          rw [finProd_congr (fun i hi => h1 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
          exact finProd_one k
        rw [hone, one_mul]
      · have hlt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkn
        rw [ih hlt (fun i hi hne => h1 i (Nat.lt_succ_of_lt hi) hne),
            h1 n (Nat.lt_succ_self n) (Ne.symm hkn), mul_one]

private theorem finProd_succ_shift {R : Type} [CommRing R] (n : Nat) (g : Nat → R) :
    finProd (n + 1) g = g 0 * finProd n (fun i => g (i + 1)) := by
  induction n with
  | zero => simp only [finProd, one_mul, mul_one]
  | succ n ih =>
      change finProd (n + 1) g * g (n + 1) = g 0 * (finProd n (fun i => g (i + 1)) * g (n + 1))
      rw [ih, mul_assoc]

-- listSumR lemmas
private theorem listSumR_append {R : Type} [CommRing R] (l₁ l₂ : List R) :
    listSumR (l₁ ++ l₂) = listSumR l₁ + listSumR l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, listSumR, zero_add]
  | cons a l₁ ih => simp only [List.cons_append, listSumR, ih, add_assoc]

private theorem listSumR_mul_left {R : Type} [CommRing R] (c : R) (l : List R) :
    c * listSumR l = listSumR (l.map (fun x => c * x)) := by
  induction l with
  | nil => simp only [List.map_nil, listSumR, mul_zero]
  | cons a l ih => simp only [List.map_cons, listSumR, mul_add, ih]

private theorem listSumR_mul_right {R : Type} [CommRing R] (l : List R) (c : R) :
    listSumR l * c = listSumR (l.map (fun x => x * c)) := by
  induction l with
  | nil => simp only [List.map_nil, listSumR, zero_mul]
  | cons a l ih => simp only [List.map_cons, listSumR, add_mul, ih]

private theorem listSumR_flatMap {R : Type} [CommRing R] {α : Type}
    (l : List α) (f : α → List R) :
    listSumR (l.flatMap f) = listSumR (l.map (fun a => listSumR (f a))) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_cons, listSumR, listSumR_append, ih]

private theorem listSumR_range {R : Type} [CommRing R] (n : Nat) (g : Nat → R) :
    listSumR ((List.range n).map g) = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, listSumR_append, ih]
      simp only [List.map_cons, List.map_nil, listSumR, add_zero, finSum]

private theorem listSumR_zero {R : Type} [CommRing R] {α : Type} (l : List α) (g : α → R)
    (h : ∀ a ∈ l, g a = 0) : listSumR (l.map g) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, listSumR]
      rw [h a (List.Mem.head l), ih (fun x hx => h x (List.Mem.tail a hx)), add_zero]

private theorem listSumR_congr {R : Type} [CommRing R] {α : Type} (l : List α) (g₁ g₂ : α → R)
    (h : ∀ a ∈ l, g₁ a = g₂ a) : listSumR (l.map g₁) = listSumR (l.map g₂) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, listSumR]
      rw [h a (List.Mem.head l), ih (fun x hx => h x (List.Mem.tail a hx))]

private theorem listSumR_map_add {R : Type} [CommRing R] {α : Type} (l : List α) (g₁ g₂ : α → R) :
    listSumR (l.map (fun a => g₁ a + g₂ a)) = listSumR (l.map g₁) + listSumR (l.map g₂) := by
  induction l with
  | nil => simp only [List.map_nil, listSumR, add_zero]
  | cons a l ih =>
      simp only [List.map_cons, listSumR, ih]
      calc (g₁ a + g₂ a) + (listSumR (l.map g₁) + listSumR (l.map g₂))
          = g₁ a + (g₂ a + (listSumR (l.map g₁) + listSumR (l.map g₂))) := add_assoc _ _ _
        _ = g₁ a + ((listSumR (l.map g₁) + g₂ a) + listSumR (l.map g₂)) := by
            rw [← add_assoc (g₂ a), add_comm (g₂ a) (listSumR (l.map g₁))]
        _ = (g₁ a + listSumR (l.map g₁)) + (g₂ a + listSumR (l.map g₂)) := by
            rw [← add_assoc, ← add_assoc, add_assoc (g₁ a + listSumR (l.map g₁))]

end RingHelpers

-- ============================================================================
-- Section 2: Strict Formal Power Series Group Aut(A^1_hat)(R)
-- ============================================================================

section StrictAutGroup

private theorem powCoeff_zero_right {R : Type} [CommRing R] {f : Nat → R} (hf : f 0 = 1) :
    ∀ n : Nat, powCoeff f n 0 = 1
  | 0 => rfl
  | n + 1 => by
      simp only [powCoeff, finSum, Nat.sub_self, zero_add, hf, mul_one]
      exact powCoeff_zero_right hf n

private theorem powCoeff_one {R : Type} [CommRing R] (f : Nat → R) (m : Nat) :
    powCoeff f 1 m = f m := by
  simp only [powCoeff]
  rw [finSum_eq_single (Nat.zero_lt_succ m)]
  · simp only [powCoeff, Nat.sub_zero, one_mul]
  · intro i _ hne
    cases i with
    | zero => exact False.elim (hne rfl)
    | succ i => simp only [powCoeff, zero_mul]

private theorem powCoeff_strictId {R : Type} [CommRing R] (n m : Nat) :
    powCoeff (strictId R) n m = if m = 0 then 1 else 0 := by
  induction n generalizing m with
  | zero =>
      cases m with
      | zero => rfl
      | succ m => rfl
  | succ n ih =>
      simp only [powCoeff]
      cases m with
      | zero =>
          simp only [finSum, Nat.sub_self, zero_add, ih 0, ite_true, strictId, mul_one]
      | succ m =>
          have hzero : finSum (m + 2) (fun j => powCoeff (strictId R) n j * strictId R (m + 1 - j)) = 0 := by
            rw [finSum_congr (fun j hj => ?_)]
            · exact finSum_zero (m + 2)
            · rw [ih j]
              cases j with
              | zero =>
                  simp only [ite_true, one_mul, Nat.sub_zero, strictId]
                  rfl
              | succ j =>
                  simp only [Nat.succ_ne_zero, ite_false, zero_mul]
          exact hzero

private theorem powCoeff_add {R : Type} [CommRing R] (f : Nat → R) (a b m : Nat) :
    powCoeff f (a + b) m = finSum (m + 1) (fun j => powCoeff f a j * powCoeff f b (m - j)) := by
  induction b generalizing m with
  | zero =>
      rw [Nat.add_zero]
      symm
      rw [finSum_eq_single (Nat.lt_succ_self m)]
      · simp only [Nat.sub_self, powCoeff, mul_one]
      · intro i hi hne
        have hpos : m - i ≠ 0 := by omega
        cases hsub : m - i with
        | zero => exact False.elim (hpos hsub)
        | succ d => simp only [powCoeff, mul_zero]
  | succ b ih =>
      rw [Nat.add_succ]
      simp only [powCoeff]
      have h1 : finSum (m + 1) (fun j => powCoeff f (a + b) j * f (m - j)) =
          finSum (m + 1) (fun j =>
            finSum (j + 1) (fun i => powCoeff f a i * (powCoeff f b (j - i) * f (m - j)))) := by
        refine finSum_congr (fun j _ => ?_)
        rw [ih j, finSum_mul_right]
        exact finSum_congr (fun i _ => mul_assoc _ _ _)
      rw [h1]
      have h1' : finSum (m + 1) (fun j => finSum (j + 1) (fun i =>
            powCoeff f a i * (powCoeff f b (j - i) * f (m - j)))) =
          finSum (m + 1) (fun j => finSum (j + 1) (fun i =>
            powCoeff f a i * (powCoeff f b (j - i) * f (m - (i + (j - i)))))) := by
        refine finSum_congr (fun j _ => finSum_congr (fun i hi => ?_))
        have : i + (j - i) = j := by omega
        rw [this]
      rw [h1', ← finSum_triangle m (fun i r => powCoeff f a i * (powCoeff f b r * f (m - (i + r))))]
      refine finSum_congr (fun i _ => ?_)
      rw [← finSum_mul_left]
      congr 1
      refine finSum_congr (fun r _ => ?_)
      have heq : m - i - r = m - (i + r) := by omega
      rw [heq]

private theorem powCoeff_congr_upto {R : Type} [CommRing R] {f g : Nat → R} {M : Nat}
    (h : ∀ k, k ≤ M → f k = g k) : ∀ n m, m ≤ M → powCoeff f n m = powCoeff g n m
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | n + 1, m, hm => by
      simp only [powCoeff]
      refine finSum_congr (fun j hj => ?_)
      rw [powCoeff_congr_upto h n j (by omega), h (m - j) (by omega)]

private theorem powCoeff_strictComp {R : Type} [CommRing R] (f g : Nat → R) (a d : Nat) :
    powCoeff (strictComp f g) a d =
      finSum (d + 1) (fun c => powCoeff f a c * powCoeff g (a + c) (d - c)) := by
  induction a generalizing d with
  | zero =>
      cases d with
      | zero => simp only [powCoeff, finSum, zero_add, Nat.add_zero, Nat.sub_self, mul_one]
      | succ d =>
          simp only [powCoeff]
          symm
          rw [finSum_congr (fun c hc => ?_)]
          · exact finSum_zero (d + 2)
          · cases c with
            | zero => simp only [powCoeff, one_mul, Nat.add_zero, Nat.sub_zero]
            | succ c => simp only [powCoeff, zero_mul]
  | succ a ih =>
      simp only [powCoeff]
      have h1 : finSum (d + 1) (fun j => powCoeff (strictComp f g) a j * strictComp f g (d - j)) =
          finSum (d + 1) (fun j =>
            finSum (j + 1) (fun c₁ =>
              finSum (d - j + 1) (fun c₂ =>
                (powCoeff f a c₁ * f c₂) *
                (powCoeff g (a + c₁) (j - c₁) * powCoeff g (c₂ + 1) (d - j - c₂))))) := by
        refine finSum_congr (fun j _ => ?_)
        rw [ih j]
        unfold strictComp
        rw [finSum_mul_right]
        refine finSum_congr (fun c₁ _ => ?_)
        rw [finSum_mul_left]
        refine finSum_congr (fun c₂ _ => ?_)
        calc (powCoeff f a c₁ * powCoeff g (a + c₁) (j - c₁)) * (f c₂ * powCoeff g (c₂ + 1) (d - j - c₂))
            = powCoeff f a c₁ * (powCoeff g (a + c₁) (j - c₁) * (f c₂ * powCoeff g (c₂ + 1) (d - j - c₂))) := mul_assoc _ _ _
          _ = powCoeff f a c₁ * (f c₂ * (powCoeff g (a + c₁) (j - c₁) * powCoeff g (c₂ + 1) (d - j - c₂))) := by
              rw [← mul_assoc (powCoeff g _ _), mul_comm (powCoeff g _ _) (f c₂), mul_assoc (f c₂)]
          _ = (powCoeff f a c₁ * f c₂) * (powCoeff g (a + c₁) (j - c₁) * powCoeff g (c₂ + 1) (d - j - c₂)) := (mul_assoc _ _ _).symm
      rw [h1]
      -- Swap outer (j, c₁) to (c₁, r = j - c₁) via finSum_triangle
      have h2 :
          finSum (d + 1) (fun j =>
            finSum (j + 1) (fun c₁ =>
              finSum (d - j + 1) (fun c₂ =>
                (powCoeff f a c₁ * f c₂) *
                (powCoeff g (a + c₁) (j - c₁) * powCoeff g (c₂ + 1) (d - j - c₂))))) =
          finSum (d + 1) (fun c₁ =>
            finSum (d - c₁ + 1) (fun r =>
              finSum (d - (c₁ + r) + 1) (fun c₂ =>
                (powCoeff f a c₁ * f c₂) *
                (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - (c₁ + r) - c₂))))) := by
        rw [finSum_triangle d (fun c₁ r =>
          finSum (d - (c₁ + r) + 1) (fun c₂ =>
            (powCoeff f a c₁ * f c₂) *
            (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - (c₁ + r) - c₂))))]
        refine finSum_congr (fun j _ => finSum_congr (fun c₁ hc₁ => ?_))
        have hadd : c₁ + (j - c₁) = j := by omega
        rw [hadd]
      rw [h2]
      -- For fixed c₁, swap (r, c₂) to (c₂, r) via finSum_triangle + finSum_rev
      have h3 :
          finSum (d + 1) (fun c₁ =>
            finSum (d - c₁ + 1) (fun r =>
              finSum (d - (c₁ + r) + 1) (fun c₂ =>
                (powCoeff f a c₁ * f c₂) *
                (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - (c₁ + r) - c₂))))) =
          finSum (d + 1) (fun c₁ =>
            finSum (d - c₁ + 1) (fun c₂ =>
              (powCoeff f a c₁ * f c₂) * powCoeff g (a + 1 + (c₁ + c₂)) (d - (c₁ + c₂)))) := by
        refine finSum_congr (fun c₁ hc₁ => ?_)
        -- Rewrite inner double sum over r + c₂ <= d - c₁
        have hswap :
            finSum (d - c₁ + 1) (fun r =>
              finSum (d - c₁ - r + 1) (fun c₂ =>
                (powCoeff f a c₁ * f c₂) *
                (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - c₁ - r - c₂)))) =
            finSum (d - c₁ + 1) (fun c₂ =>
              finSum (d - c₁ - c₂ + 1) (fun r =>
                (powCoeff f a c₁ * f c₂) *
                (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - c₁ - c₂ - r)))) := by
          have hl : finSum (d - c₁ + 1) (fun r =>
              finSum (d - c₁ - r + 1) (fun c₂ =>
                (powCoeff f a c₁ * f c₂) *
                (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - c₁ - r - c₂)))) =
              finSum (d - c₁ + 1) (fun r =>
                finSum (d - c₁ - r + 1) (fun c₂ =>
                  (powCoeff f a c₁ * f c₂) *
                  (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - c₁ - (r + c₂))))) :=
            finSum_congr (fun r _ => finSum_congr (fun c₂ _ => by rw [Nat.sub_sub]))
          have hr : finSum (d - c₁ + 1) (fun c₂ =>
              finSum (d - c₁ - c₂ + 1) (fun r =>
                (powCoeff f a c₁ * f c₂) *
                (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - c₁ - c₂ - r)))) =
              finSum (d - c₁ + 1) (fun c₂ =>
                finSum (d - c₁ - c₂ + 1) (fun r =>
                  (powCoeff f a c₁ * f c₂) *
                  (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - c₁ - (c₂ + r))))) :=
            finSum_congr (fun c₂ _ => finSum_congr (fun r _ => by rw [Nat.sub_sub]))
          rw [hl, hr]
          rw [finSum_triangle (d - c₁) (fun r c₂ =>
            (powCoeff f a c₁ * f c₂) *
            (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - c₁ - (r + c₂))))]
          rw [finSum_triangle (d - c₁) (fun c₂ r =>
            (powCoeff f a c₁ * f c₂) *
            (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - c₁ - (c₂ + r))))]
          refine finSum_congr (fun k _ => ?_)
          rw [← finSum_rev k (fun r =>
            (powCoeff f a c₁ * f (k - r)) *
            (powCoeff g (a + c₁) r * powCoeff g (k - r + 1) (d - c₁ - (r + (k - r)))))]
          refine finSum_congr (fun c₂ hc₂ => ?_)
          have h1' : k - (k - c₂) = c₂ := by omega
          have h2' : (k - c₂) + c₂ = c₂ + (k - c₂) := by omega
          rw [h1', h2']
        -- Actually cleaner: use congr before hswap
        have hstep1 :
            finSum (d - c₁ + 1) (fun r =>
              finSum (d - (c₁ + r) + 1) (fun c₂ =>
                (powCoeff f a c₁ * f c₂) *
                (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - (c₁ + r) - c₂)))) =
            finSum (d - c₁ + 1) (fun r =>
              finSum (d - c₁ - r + 1) (fun c₂ =>
                (powCoeff f a c₁ * f c₂) *
                (powCoeff g (a + c₁) r * powCoeff g (c₂ + 1) (d - c₁ - r - c₂)))) := by
          refine finSum_congr (fun r hr => ?_)
          have heq : d - (c₁ + r) = d - c₁ - r := by omega
          rw [heq]
        rw [hstep1, hswap]
        refine finSum_congr (fun c₂ hc₂ => ?_)
        rw [← finSum_mul_left]
        congr 1
        have hadd1 : a + 1 + (c₁ + c₂) = (a + c₁) + (c₂ + 1) := by omega
        have hsub1 : d - (c₁ + c₂) = d - c₁ - c₂ := by omega
        rw [hadd1, hsub1, powCoeff_add]
      rw [h3]
      -- Now group (c₁, c₂) by c = c₁ + c₂ via finSum_triangle
      rw [finSum_triangle d (fun c₁ c₂ =>
        (powCoeff f a c₁ * f c₂) * powCoeff g (a + 1 + (c₁ + c₂)) (d - (c₁ + c₂)))]
      refine finSum_congr (fun c hc => ?_)
      have hpull : finSum (c + 1) (fun c₁ =>
          (powCoeff f a c₁ * f (c - c₁)) * powCoeff g (a + 1 + (c₁ + (c - c₁))) (d - (c₁ + (c - c₁)))) =
          finSum (c + 1) (fun c₁ => (powCoeff f a c₁ * f (c - c₁)) * powCoeff g (a + 1 + c) (d - c)) := by
        refine finSum_congr (fun c₁ hc₁ => ?_)
        have hsum : c₁ + (c - c₁) = c := by omega
        rw [hsum]
      rw [hpull, ← finSum_mul_right]

private theorem strictComp_zero {R : Type} [CommRing R] {f g : Nat → R}
    (hf : f 0 = 1) (hg : g 0 = 1) : strictComp f g 0 = 1 := by
  simp only [strictComp, finSum, Nat.sub_self, zero_add, hf, one_mul]
  exact (powCoeff_one g 0).trans hg

private theorem strictComp_id_left {R : Type} [CommRing R] {f : Nat → R} :
    strictComp (strictId R) f = f := by
  funext m
  unfold strictComp
  rw [finSum_eq_single (Nat.zero_lt_succ m)]
  · simp only [strictId, ite_true, one_mul, Nat.sub_zero]
    exact powCoeff_one f m
  · intro j _ hne
    simp only [strictId, if_neg hne, zero_mul]

private theorem strictComp_id_right {R : Type} [CommRing R] {f : Nat → R} :
    strictComp f (strictId R) = f := by
  funext m
  unfold strictComp
  rw [finSum_eq_single (Nat.lt_succ_self m)]
  · rw [Nat.sub_self, powCoeff_strictId, if_pos rfl, mul_one]
  · intro j hj hne
    rw [powCoeff_strictId, if_neg (by omega), mul_zero]

private theorem strictComp_assoc {R : Type} [CommRing R] (f g h : Nat → R) :
    strictComp (strictComp f g) h = strictComp f (strictComp g h) := by
  funext m
  unfold strictComp
  have hlhs :
      finSum (m + 1) (fun j =>
        finSum (j + 1) (fun i => f i * powCoeff g (i + 1) (j - i)) * powCoeff h (j + 1) (m - j)) =
      finSum (m + 1) (fun j =>
        finSum (j + 1) (fun i =>
          f i * (powCoeff g (i + 1) (j - i) * powCoeff h (i + 1 + (j - i)) (m - i - (j - i))))) := by
    refine finSum_congr (fun j _ => ?_)
    rw [finSum_mul_right]
    refine finSum_congr (fun i hi => ?_)
    have h1 : i + 1 + (j - i) = j + 1 := by omega
    have h2 : m - i - (j - i) = m - j := by omega
    rw [h1, h2, mul_assoc]
  rw [hlhs]
  rw [← finSum_triangle m (fun i c => f i * (powCoeff g (i + 1) c * powCoeff h (i + 1 + c) (m - i - c)))]
  refine finSum_congr (fun i _ => ?_)
  rw [← finSum_mul_left, ← powCoeff_strictComp g h (i + 1) (m - i)]
  rfl

-- Constructive compositional inverse via structural recursion on prefix list
private def invList {R : Type} [CommRing R] (f : Nat → R) : Nat → List R
  | 0 => [1]
  | n + 1 =>
      let L := invList f n
      let g : Nat → R := fun i => L.getD i 0
      L ++ [-finSum (n + 1) (fun j => f (j + 1) * powCoeff g (j + 2) (n - j))]

private theorem invList_length {R : Type} [CommRing R] (f : Nat → R) (n : Nat) :
    (invList f n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [invList, List.length_append, ih, List.length_singleton]

private theorem invList_getD_le {R : Type} [CommRing R] (f : Nat → R) {m n : Nat} (hmn : m ≤ n)
    (i : Nat) (hi : i ≤ m) :
    (invList f n).getD i 0 = (invList f m).getD i 0 := by
  induction n with
  | zero =>
      have : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst this; rfl
  | succ n ih =>
      by_cases hle : m ≤ n
      · change (invList f n ++ [_]).getD i 0 = (invList f m).getD i 0
        have hlt : i < (invList f n).length := by rw [invList_length]; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact ih hle
      · have heq : m = n + 1 := by omega
        subst heq; rfl

private def invFn {R : Type} [CommRing R] (f : Nat → R) (m : Nat) : R :=
  (invList f m).getD m 0

private theorem invFn_zero {R : Type} [CommRing R] (f : Nat → R) : invFn f 0 = 1 := rfl

private theorem invFn_eq_invList {R : Type} [CommRing R] (f : Nat → R) {k n : Nat} (hkn : k ≤ n) :
    invFn f k = (invList f n).getD k 0 :=
  (invList_getD_le f hkn k (Nat.le_refl k)).symm

private theorem strictComp_invFn_right {R : Type} [CommRing R] {f : Nat → R} (hf : f 0 = 1) :
    strictComp f (invFn f) = strictId R := by
  funext m
  cases m with
  | zero => exact strictComp_zero hf (invFn_zero f)
  | succ n =>
      unfold strictComp
      rw [finSum_succ_shift (n + 1)]
      simp only [hf, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      change powCoeff (invFn f) 1 (n + 1) +
        finSum (n + 1) (fun j => f (j + 1) * powCoeff (invFn f) (j + 2) (n - j)) = strictId R (n + 1)
      rw [powCoeff_one]
      have hval : invFn f (n + 1) =
          -finSum (n + 1) (fun j => f (j + 1) * powCoeff (fun i => (invList f n).getD i 0) (j + 2) (n - j)) := by
        unfold invFn
        change (invList f n ++ [-finSum (n + 1) (fun j => f (j + 1) *
          powCoeff (fun i => (invList f n).getD i 0) (j + 2) (n - j))]).getD (n + 1) 0 = _
        have hlen : (invList f n).length = n + 1 := invList_length f n
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
            hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hsum : finSum (n + 1) (fun j => f (j + 1) * powCoeff (invFn f) (j + 2) (n - j)) =
          finSum (n + 1) (fun j => f (j + 1) * powCoeff (fun i => (invList f n).getD i 0) (j + 2) (n - j)) := by
        refine finSum_congr (fun j _ => ?_)
        congr 1
        exact powCoeff_congr_upto (fun k hk => invFn_eq_invList f hk) (j + 2) (n - j) (by omega)
      rw [hval, hsum, neg_add_cancel]
      rfl

private theorem strictComp_inv_exists {R : Type} [CommRing R] {f : Nat → R} (hf : f 0 = 1) :
    ∃ g : Nat → R, g 0 = 1 ∧ strictComp f g = strictId R ∧ strictComp g f = strictId R := by
  let g := invFn f
  have hg : g 0 = 1 := invFn_zero f
  have hfg : strictComp f g = strictId R := strictComp_invFn_right hf
  let h := invFn g
  have hh : h 0 = 1 := invFn_zero g
  have hgh : strictComp g h = strictId R := strictComp_invFn_right hg
  have hgf : strictComp g f = strictId R := by
    calc strictComp g f = strictComp g (strictComp f (strictId R)) := by rw [strictComp_id_right]
      _ = strictComp g (strictComp f (strictComp g h)) := by rw [hgh]
      _ = strictComp g (strictComp (strictComp f g) h) := by rw [strictComp_assoc f g h]
      _ = strictComp g (strictComp (strictId R) h) := by rw [hfg]
      _ = strictComp g h := by rw [strictComp_id_left]
      _ = strictId R := hgh
  exact ⟨g, hg, hfg, hgf⟩

end StrictAutGroup


-- ============================================================================
-- Section 3: Monomials, Infinite Polynomial Ring InfPoly, and Pullback
-- ============================================================================

section MonomialAndPoly

private theorem monExp_nil (i : Nat) : monExp [] i = 0 := rfl

private theorem monExp_cons_zero (a : Nat) (l : List Nat) : monExp (a :: l) 0 = a := rfl

private theorem monExp_cons_succ (a : Nat) (l : List Nat) (i : Nat) :
    monExp (a :: l) (i + 1) = monExp l i := rfl

private theorem monExp_of_length_le {m : List Nat} {i : Nat} (h : m.length ≤ i) :
    monExp m i = 0 := by
  induction m generalizing i with
  | nil => rfl
  | cons a l ih =>
      cases i with
      | zero => exact False.elim (Nat.not_lt_zero _ h)
      | succ i => exact ih (Nat.le_of_succ_le_succ h)

private theorem monExp_trim (m : List Nat) (i : Nat) : monExp (trim m) i = monExp m i := by
  induction m generalizing i with
  | nil => rfl
  | cons a l ih =>
      unfold trim
      cases h : trim l with
      | nil =>
          by_cases ha : a = 0
          · subst ha
            simp only [ite_true]
            cases i with
            | zero => rfl
            | succ i =>
                have := ih i
                rw [h] at this
                exact this
          · simp only [if_neg ha]
            cases i with
            | zero => rfl
            | succ i =>
                have := ih i
                rw [h] at this
                exact this
      | cons b l' =>
          cases i with
          | zero => rfl
          | succ i =>
              have := ih i
              rw [h] at this
              exact this

private theorem trim_eq_nil_iff (m : List Nat) : trim m = [] ↔ ∀ i, monExp m i = 0 := by
  constructor
  · intro h i
    rw [← monExp_trim, h]
    rfl
  · induction m with
    | nil => intro _; rfl
    | cons a l ih =>
        intro h
        have ha : a = 0 := h 0
        have hl : trim l = [] := ih (fun i => h (i + 1))
        unfold trim
        rw [hl, if_pos ha]

private theorem trim_eq_iff (m₁ m₂ : List Nat) :
    trim m₁ = trim m₂ ↔ ∀ i, monExp m₁ i = monExp m₂ i := by
  constructor
  · intro h i
    rw [← monExp_trim m₁ i, ← monExp_trim m₂ i, h]
  · induction m₁ generalizing m₂ with
    | nil =>
        intro h
        symm
        exact (trim_eq_nil_iff m₂).2 (fun i => (h i).symm)
    | cons a l₁ ih =>
        intro h
        cases m₂ with
        | nil =>
            exact (trim_eq_nil_iff (a :: l₁)).2 (fun i => h i)
        | cons b l₂ =>
            have hab : a = b := h 0
            have hl : trim l₁ = trim l₂ := ih l₂ (fun i => h (i + 1))
            subst hab
            unfold trim
            rw [hl]

private theorem trim_idem (m : List Nat) : trim (trim m) = trim m :=
  (trim_eq_iff _ _).2 (fun i => monExp_trim m i)

private theorem trim_length_le (m : List Nat) : (trim m).length ≤ m.length := by
  induction m with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
      unfold trim
      cases h : trim l with
      | nil =>
          by_cases ha : a = 0
          · simp only [if_pos ha, List.length_nil]; omega
          · simp only [if_neg ha, List.length_cons, List.length_nil]; omega
      | cons b l' =>
          rw [h] at ih
          simp only [List.length_cons] at ih ⊢
          omega

private theorem monExp_monMulRaw (m₁ m₂ : List Nat) (i : Nat) :
    monExp (monMulRaw m₁ m₂) i = monExp m₁ i + monExp m₂ i := by
  induction m₁ generalizing m₂ i with
  | nil => simp only [monMulRaw, monExp_nil, Nat.zero_add]
  | cons a l₁ ih =>
      cases m₂ with
      | nil => simp only [monMulRaw, monExp_nil, Nat.add_zero]
      | cons b l₂ =>
          cases i with
          | zero => rfl
          | succ i => exact ih l₂ i

private theorem monExp_monMul (m₁ m₂ : List Nat) (i : Nat) :
    monExp (monMul m₁ m₂) i = monExp m₁ i + monExp m₂ i := by
  unfold monMul
  rw [monExp_trim, monExp_monMulRaw]

private theorem monMul_trim_left (m₁ m₂ : List Nat) : monMul (trim m₁) m₂ = monMul m₁ m₂ :=
  (trim_eq_iff _ _).2 (fun i => by rw [monExp_monMulRaw, monExp_monMulRaw, monExp_trim])

private theorem monMul_trim_right (m₁ m₂ : List Nat) : monMul m₁ (trim m₂) = monMul m₁ m₂ :=
  (trim_eq_iff _ _).2 (fun i => by rw [monExp_monMulRaw, monExp_monMulRaw, monExp_trim])

private theorem trim_monMul (m₁ m₂ : List Nat) : trim (monMul m₁ m₂) = monMul m₁ m₂ :=
  trim_idem _

private theorem monMul_comm (m₁ m₂ : List Nat) : monMul m₁ m₂ = monMul m₂ m₁ :=
  (trim_eq_iff _ _).2 (fun i => by rw [monExp_monMulRaw, monExp_monMulRaw, Nat.add_comm])

private theorem monMul_assoc (m₁ m₂ m₃ : List Nat) :
    monMul (monMul m₁ m₂) m₃ = monMul m₁ (monMul m₂ m₃) :=
  (trim_eq_iff _ _).2 (fun i => by
    rw [monExp_monMulRaw, monExp_monMulRaw, monExp_monMul, monExp_monMul, Nat.add_assoc])

private theorem monMul_nil_left (m : List Nat) : monMul [] m = trim m := rfl

private theorem monMul_nil_right (m : List Nat) : monMul m [] = trim m := by
  rw [monMul_comm]; rfl

private theorem monExp_monPowVar (i e j : Nat) :
    monExp (monPowVar i e) j = if j = i then e else 0 := by
  unfold monPowVar
  by_cases he : e = 0
  · subst he
    simp only [ite_true, monExp_nil, ite_self]
  · simp only [if_neg he]
    induction i generalizing j with
    | zero =>
        cases j with
        | zero => rfl
        | succ j => simp only [List.replicate_zero, List.nil_append, monExp_cons_succ, monExp_nil, Nat.succ_ne_zero, ite_false]
    | succ i ih =>
        cases j with
        | zero =>
            simp only [List.replicate_succ, List.cons_append, monExp_cons_zero]
            exact (if_neg (Nat.zero_ne_add_one i)).symm
        | succ j =>
            simp only [List.replicate_succ, List.cons_append, monExp_cons_succ]
            rw [ih j]
            by_cases hji : j = i
            · subst hji; simp only [ite_true]
            · simp only [if_neg hji, if_neg (fun h => hji (Nat.succ.inj h))]

private theorem monPowVar_length (i e : Nat) (he : e ≠ 0) :
    (monPowVar i e).length = i + 1 := by
  unfold monPowVar
  rw [if_neg he, List.length_append, List.length_replicate, List.length_singleton]

private theorem trim_monPowVar (i e : Nat) : trim (monPowVar i e) = monPowVar i e := by
  unfold monPowVar
  by_cases he : e = 0
  · rw [if_pos he]; rfl
  · rw [if_neg he]
    induction i with
    | zero =>
        simp only [List.replicate_zero, List.nil_append, trim, if_neg he]
    | succ i ih =>
        simp only [List.replicate_succ, List.cons_append]
        unfold trim
        rw [ih]
        cases h : List.replicate i 0 ++ [e] with
        | nil =>
            have : (List.replicate i 0 ++ [e]).length = 0 := by rw [h]; rfl
            rw [List.length_append, List.length_singleton] at this
            omega
        | cons _ _ => rfl

private theorem monExp_monVar (i j : Nat) :
    monExp (monVar i) j = if j = i then 1 else 0 :=
  monExp_monPowVar i 1 j

private theorem trim_monVar (i : Nat) : trim (monVar i) = monVar i :=
  trim_monPowVar i 1

private theorem monExp_monDec (α : List Nat) (i j : Nat) :
    monExp (monDec α i) j = if j = i then monExp α i - 1 else monExp α j := by
  induction α generalizing i j with
  | nil => simp only [monDec, monExp_nil, Nat.zero_sub, ite_self]
  | cons a l ih =>
      cases i with
      | zero =>
          simp only [monDec]
          rw [monExp_trim]
          cases j with
          | zero => rfl
          | succ j => simp only [monExp_cons_succ, Nat.succ_ne_zero, ite_false]
      | succ i =>
          simp only [monDec]
          rw [monExp_trim]
          cases j with
          | zero =>
              simp only [monExp_cons_zero]
              exact (if_neg (Nat.zero_ne_add_one i)).symm
          | succ j =>
              simp only [monExp_cons_succ]
              rw [ih i j]
              by_cases hji : j = i
              · subst hji; simp only [ite_true]
              · simp only [if_neg hji, if_neg (fun h => hji (Nat.succ.inj h))]

private theorem listSum_append (l₁ l₂ : List Nat) :
    listSum (l₁ ++ l₂) = listSum l₁ + listSum l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, listSum, Nat.zero_add]
  | cons a l₁ ih => simp only [List.cons_append, listSum, ih, Nat.add_assoc]

private theorem listSum_replicate_zero (n : Nat) : listSum (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, listSum, Nat.zero_add, ih]

private theorem listSum_trim (m : List Nat) : listSum (trim m) = listSum m := by
  induction m with
  | nil => rfl
  | cons a l ih =>
      unfold trim
      cases h : trim l with
      | nil =>
          rw [h] at ih
          have hl0 : listSum l = 0 := ih.symm
          by_cases ha : a = 0
          · subst ha; simp only [ite_true, listSum, hl0]
          · simp only [if_neg ha, listSum, hl0, Nat.add_zero]
      | cons b l' =>
          rw [h] at ih
          change a + listSum (b :: l') = a + listSum l
          rw [ih]

private theorem listSum_monMulRaw (m₁ m₂ : List Nat) :
    listSum (monMulRaw m₁ m₂) = listSum m₁ + listSum m₂ := by
  induction m₁ generalizing m₂ with
  | nil => simp only [monMulRaw, listSum, Nat.zero_add]
  | cons a l₁ ih =>
      cases m₂ with
      | nil => simp only [monMulRaw, listSum, Nat.add_zero]
      | cons b l₂ =>
          simp only [monMulRaw, listSum, ih]
          omega

private theorem listSum_monMul (m₁ m₂ : List Nat) :
    listSum (monMul m₁ m₂) = listSum m₁ + listSum m₂ := by
  unfold monMul
  rw [listSum_trim, listSum_monMulRaw]

private theorem listSum_monPowVar (i e : Nat) : listSum (monPowVar i e) = e := by
  unfold monPowVar
  by_cases he : e = 0
  · subst he; rfl
  · rw [if_neg he, listSum_append, listSum_replicate_zero]
    simp only [listSum, Nat.zero_add, Nat.add_zero]

private theorem omegaWeightAux_trim (k : Nat) (m : List Nat) :
    omegaWeightAux k (trim m) = omegaWeightAux k m := by
  induction m generalizing k with
  | nil => rfl
  | cons a l ih =>
      unfold trim
      cases h : trim l with
      | nil =>
          have hl0 : omegaWeightAux (k + 1) l = 0 := by
            have := ih (k + 1)
            rw [h] at this
            exact this.symm
          by_cases ha : a = 0
          · subst ha; simp only [ite_true, omegaWeightAux, Nat.mul_zero, Nat.zero_add, hl0]
          · simp only [if_neg ha, omegaWeightAux, hl0, Nat.add_zero]
      | cons b l' =>
          change k * a + omegaWeightAux (k + 1) (b :: l') = k * a + omegaWeightAux (k + 1) l
          have := ih (k + 1)
          rw [h] at this
          rw [this]

private theorem omegaWeight_trim (m : List Nat) : omegaWeight (trim m) = omegaWeight m :=
  omegaWeightAux_trim 1 m

private theorem omegaWeightAux_append (k : Nat) (l₁ l₂ : List Nat) :
    omegaWeightAux k (l₁ ++ l₂) = omegaWeightAux k l₁ + omegaWeightAux (k + l₁.length) l₂ := by
  induction l₁ generalizing k with
  | nil => simp only [List.nil_append, List.length_nil, Nat.add_zero, omegaWeightAux, Nat.zero_add]
  | cons a l₁ ih =>
      simp only [List.cons_append, List.length_cons, omegaWeightAux, ih]
      have h1 : k + 1 + l₁.length = k + (l₁.length + 1) := by omega
      rw [h1, Nat.add_assoc]

private theorem omegaWeightAux_monMulRaw (k : Nat) (m₁ m₂ : List Nat) :
    omegaWeightAux k (monMulRaw m₁ m₂) = omegaWeightAux k m₁ + omegaWeightAux k m₂ := by
  induction m₁ generalizing k m₂ with
  | nil => simp only [monMulRaw, omegaWeightAux, Nat.zero_add]
  | cons a l₁ ih =>
      cases m₂ with
      | nil => simp only [monMulRaw, omegaWeightAux, Nat.add_zero]
      | cons b l₂ =>
          simp only [monMulRaw, omegaWeightAux, ih, Nat.mul_add]
          omega

private theorem omegaWeight_monMul (m₁ m₂ : List Nat) :
    omegaWeight (monMul m₁ m₂) = omegaWeight m₁ + omegaWeight m₂ := by
  unfold monMul omegaWeight
  rw [omegaWeightAux_trim, omegaWeightAux_monMulRaw]

private theorem omegaWeight_monPowVar (i e : Nat) :
    omegaWeight (monPowVar i e) = (i + 1) * e := by
  unfold monPowVar
  by_cases he : e = 0
  · subst he; simp only [ite_true, omegaWeight, omegaWeightAux, Nat.mul_zero]
  · rw [if_neg he]
    unfold omegaWeight
    rw [omegaWeightAux_append, List.length_replicate]
    have hrep : ∀ k n, omegaWeightAux k (List.replicate n 0) = 0 := by
      intro k n
      induction n generalizing k with
      | zero => rfl
      | succ n ih => simp only [List.replicate_succ, omegaWeightAux, Nat.mul_zero, Nat.zero_add, ih]
    rw [hrep 1 i, Nat.zero_add]
    simp only [omegaWeightAux, Nat.add_zero]
    have : 1 + i = i + 1 := by omega
    rw [this]

private theorem omegaWeight_ge_length_of_trimmed {m : List Nat} (ht : trim m = m) :
    m.length ≤ omegaWeight m := by
  have hsharp : ∀ (k : Nat) (l : List Nat), 1 ≤ k → trim l = l → l ≠ [] →
      k + l.length - 1 ≤ omegaWeightAux k l := by
    intro k l
    induction l generalizing k with
    | nil => intro _ _ hne; exact False.elim (hne rfl)
    | cons a l ih =>
        intro hk h _
        cases l with
        | nil =>
            by_cases ha : a = 0
            · subst ha; simp only [trim, ite_true] at h; cases h
            · simp only [List.length_singleton, omegaWeightAux, Nat.add_zero]
              have : k * 1 ≤ k * a := Nat.mul_le_mul_left k (by omega)
              omega
        | cons b l' =>
            have htl : trim (b :: l') = b :: l' := by
              unfold trim at h
              cases h1 : trim (b :: l') with
              | nil =>
                  rw [h1] at h
                  by_cases ha : a = 0
                  · rw [if_pos ha] at h; cases h
                  · rw [if_neg ha] at h
                    have := congrArg List.length h
                    simp only [List.length_cons, List.length_nil] at this
                    omega
              | cons c l'' =>
                  rw [h1] at h
                  exact (List.cons.inj h).2
            have ih' := ih (k + 1) (by omega) htl (by intro hc; cases hc)
            simp only [List.length_cons, omegaWeightAux] at ih' ⊢
            omega
  cases m with
  | nil => exact Nat.le_refl 0
  | cons a l =>
      have := hsharp 1 (a :: l) (Nat.le_refl 1) ht (by intro hc; cases hc)
      unfold omegaWeight
      omega

-- RawPoly coefficient lemmas
private theorem rawCoeff_trim (P : RawPoly) (m : List Nat) :
    rawCoeff P (trim m) = rawCoeff P m := by
  induction P with
  | nil => rfl
  | cons p rest ih =>
      simp only [rawCoeff, trim_idem, ih]

private theorem rawCoeff_polyAdd (P Q : RawPoly) (m : List Nat) :
    rawCoeff (polyAdd P Q) m = rawCoeff P m + rawCoeff Q m := by
  induction P with
  | nil => simp only [polyAdd, List.nil_append, rawCoeff, Int.zero_add]
  | cons p rest ih =>
      change (if trim p.1 = trim m then p.2 else 0) + rawCoeff (polyAdd rest Q) m =
        ((if trim p.1 = trim m then p.2 else 0) + rawCoeff rest m) + rawCoeff Q m
      rw [ih, Int.add_assoc]

private theorem rawCoeff_polyNeg (P : RawPoly) (m : List Nat) :
    rawCoeff (polyNeg P) m = -rawCoeff P m := by
  induction P with
  | nil => rfl
  | cons p rest ih =>
      change (if trim p.1 = trim m then -p.2 else 0) + rawCoeff (polyNeg rest) m =
        -((if trim p.1 = trim m then p.2 else 0) + rawCoeff rest m)
      rw [ih, Int.neg_add]
      by_cases h : trim p.1 = trim m
      · simp only [if_pos h]
      · simp only [if_neg h, Int.neg_zero]

private theorem rawCoeff_polySmul (c : Int) (P : RawPoly) (m : List Nat) :
    rawCoeff (polySmul c P) m = c * rawCoeff P m := by
  induction P with
  | nil => simp only [polySmul, List.map_nil, rawCoeff, Int.mul_zero]
  | cons p rest ih =>
      change (if trim p.1 = trim m then c * p.2 else 0) + rawCoeff (polySmul c rest) m =
        c * ((if trim p.1 = trim m then p.2 else 0) + rawCoeff rest m)
      rw [ih, Int.mul_add]
      by_cases h : trim p.1 = trim m
      · simp only [if_pos h]
      · simp only [if_neg h, Int.mul_zero]

private theorem rawCoeff_flatMap {α : Type} (l : List α) (f : α → RawPoly) (m : List Nat) :
    rawCoeff (l.flatMap f) m = listSumR (l.map (fun a => rawCoeff (f a) m)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      change rawCoeff (polyAdd (f a) (l.flatMap f)) m = rawCoeff (f a) m + listSumR (l.map (fun a => rawCoeff (f a) m))
      rw [rawCoeff_polyAdd, ih]

private theorem rawCoeff_foldr_add {α : Type} (l : List α) (f : α → RawPoly) (m : List Nat) :
    rawCoeff (l.foldr (fun a acc => polyAdd (f a) acc) polyZero) m =
      listSumR (l.map (fun a => rawCoeff (f a) m)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.foldr_cons, List.map_cons, listSumR, rawCoeff_polyAdd, ih]

private theorem rawCoeff_single (α : List Nat) (c : Int) (m : List Nat) :
    rawCoeff [(α, c)] m = if trim α = trim m then c else 0 := by
  simp only [rawCoeff, Int.add_zero]

-- splitPairs fundamental lemmas
private theorem splitPairs_sum_eq {β : List Nat} {p : List Nat × List Nat}
    (hp : p ∈ splitPairs β) : monMulRaw p.1 p.2 = β := by
  induction β generalizing p with
  | nil =>
      simp only [splitPairs, List.mem_singleton] at hp
      subst hp; rfl
  | cons a l ih =>
      simp only [splitPairs, List.mem_flatMap, List.mem_range, List.mem_map] at hp
      rcases hp with ⟨c, hc, q, hq, rfl⟩
      simp only [monMulRaw]
      rw [ih hq]
      congr 1
      omega

private theorem splitPairs_single {α₁ α₂ β : List Nat} (g : List Nat × List Nat → Int)
    (h : ∀ p ∈ splitPairs β, (trim α₁ = trim p.1 ∧ trim α₂ = trim p.2) → False) :
    listSumR ((splitPairs β).map (fun p =>
      if trim α₁ = trim p.1 ∧ trim α₂ = trim p.2 then g p else 0)) = 0 := by
  refine listSumR_zero _ _ (fun p hp => ?_)
  by_cases hcond : trim α₁ = trim p.1 ∧ trim α₂ = trim p.2
  · exact False.elim (h p hp hcond)
  · rw [if_neg hcond]

private theorem rawCoeff_polyMul_splitPairs (P Q : RawPoly) (β : List Nat) :
    rawCoeff (polyMul P Q) β =
      listSumR ((splitPairs β).map (fun p => rawCoeff P p.1 * rawCoeff Q p.2)) := by
  -- Prove for single monomials first, then extend by bilinearity
  have hsingle : ∀ (α₁ α₂ : List Nat) (c₁ c₂ : Int) (β : List Nat),
      (if trim (monMul α₁ α₂) = trim β then c₁ * c₂ else 0) =
      listSumR ((splitPairs β).map (fun p =>
        (if trim α₁ = trim p.1 then c₁ else 0) * (if trim α₂ = trim p.2 then c₂ else 0))) := by
    intro α₁ α₂ c₁ c₂ β
    induction β generalizing α₁ α₂ with
    | nil =>
        simp only [splitPairs, List.map_cons, List.map_nil, listSumR, add_zero]
        by_cases h1 : trim α₁ = []
        · by_cases h2 : trim α₂ = []
          · have hm : trim (monMul α₁ α₂) = [] :=
              (trim_eq_nil_iff _).2 (fun i => by
                rw [monExp_monMul, (trim_eq_nil_iff _).1 h1 i, (trim_eq_nil_iff _).1 h2 i])
            simp only [hm, h1, h2, trim, ite_true]
          · have hm : trim (monMul α₁ α₂) ≠ [] := by
              intro h0
              apply h2
              exact (trim_eq_nil_iff _).2 (fun i => by
                have := (trim_eq_nil_iff _).1 h0 i
                rw [monExp_monMul] at this
                omega)
            change (if trim (monMul α₁ α₂) = [] then c₁ * c₂ else 0) = (if trim α₁ = [] then c₁ else 0) * (if trim α₂ = [] then c₂ else 0)
            rw [if_neg hm, if_neg h2, Int.mul_zero]
        · have hm : trim (monMul α₁ α₂) ≠ [] := by
            intro h0
            apply h1
            exact (trim_eq_nil_iff _).2 (fun i => by
              have := (trim_eq_nil_iff _).1 h0 i
              rw [monExp_monMul] at this
              omega)
          change (if trim (monMul α₁ α₂) = [] then c₁ * c₂ else 0) = (if trim α₁ = [] then c₁ else 0) * (if trim α₂ = [] then c₂ else 0)
          rw [if_neg hm, if_neg h1, Int.zero_mul]
    | cons b l ih =>
        simp only [splitPairs, List.map_flatMap, listSumR_flatMap, List.map_map]
        rw [listSumR_range]
        simp only [Function.comp_def]
        let a₁ := monExp α₁ 0
        let a₂ := monExp α₂ 0
        let t₁ := α₁.tail
        let t₂ := α₂.tail
        have hα₁ : ∀ i, monExp α₁ i = monExp (a₁ :: t₁) i := by
          intro i
          cases α₁ with
          | nil => cases i <;> rfl
          | cons x xs => rfl
        have hα₂ : ∀ i, monExp α₂ i = monExp (a₂ :: t₂) i := by
          intro i
          cases α₂ with
          | nil => cases i <;> rfl
          | cons x xs => rfl
        have htrim_cons : ∀ (x y : Nat) (u v : List Nat),
            trim (x :: u) = trim (y :: v) ↔ x = y ∧ trim u = trim v := by
          intro x y u v
          rw [trim_eq_iff, trim_eq_iff]
          constructor
          · intro h
            exact ⟨h 0, fun i => h (i + 1)⟩
          · rintro ⟨h0, ht⟩ i
            cases i with
            | zero => exact h0
            | succ i => exact ht i
        by_cases hsum : a₁ + a₂ = b
        · have ha₁_lt : a₁ < b + 1 := by omega
          rw [finSum_eq_single ha₁_lt]
          · have hsub : b - a₁ = a₂ := by omega
            rw [hsub]
            have hstep : listSumR ((splitPairs l).map (fun p =>
                (if trim α₁ = trim (a₁ :: p.1) then c₁ else 0) *
                (if trim α₂ = trim (a₂ :: p.2) then c₂ else 0))) =
                listSumR ((splitPairs l).map (fun p =>
                  (if trim t₁ = trim p.1 then c₁ else 0) *
                  (if trim t₂ = trim p.2 then c₂ else 0))) := by
              refine listSumR_congr _ _ _ (fun p _ => ?_)
              have e1 : trim α₁ = trim (a₁ :: p.1) ↔ trim t₁ = trim p.1 := by
                rw [(trim_eq_iff α₁ (a₁ :: t₁)).2 hα₁, htrim_cons]
                simp only [true_and]
              have e2 : trim α₂ = trim (a₂ :: p.2) ↔ trim t₂ = trim p.2 := by
                rw [(trim_eq_iff α₂ (a₂ :: t₂)).2 hα₂, htrim_cons]
                simp only [true_and]
              simp only [e1, e2]
            rw [hstep, ← ih t₁ t₂]
            have em : trim (monMul α₁ α₂) = trim (b :: l) ↔ trim (monMul t₁ t₂) = trim l := by
              have hmul_eq : trim (monMul α₁ α₂) = trim ((a₁ + a₂) :: monMul t₁ t₂) :=
                (trim_eq_iff _ _).2 (fun i => by
                  rw [monExp_monMul]
                  cases i with
                  | zero => rfl
                  | succ i =>
                      rw [monExp_cons_succ, monExp_monMul, hα₁ (i + 1), hα₂ (i + 1)]
                      rfl)
              rw [hmul_eq, hsum, htrim_cons]
              simp only [true_and]
            by_cases htm : trim (monMul t₁ t₂) = trim l
            · rw [if_pos htm, if_pos (em.2 htm)]
            · rw [if_neg htm, if_neg (fun h => htm (em.1 h))]
          · intro c hc hne
            refine listSumR_zero _ _ (fun p _ => ?_)
            have e1 : trim α₁ ≠ trim (c :: p.1) := by
              intro heq
              have := (trim_eq_iff _ _).1 heq 0
              exact hne this.symm
            rw [if_neg e1, Int.zero_mul]
        · have hmne : trim (monMul α₁ α₂) ≠ trim (b :: l) := by
            intro heq
            have := (trim_eq_iff _ _).1 heq 0
            rw [monExp_monMul] at this
            exact hsum this
          rw [if_neg hmne]
          symm
          rw [finSum_congr (fun c hc => ?_)]
          · exact finSum_zero (b + 1)
          · refine listSumR_zero _ _ (fun p _ => ?_)
            by_cases hc1 : c = a₁
            · subst hc1
              have e2 : trim α₂ ≠ trim ((b - a₁) :: p.2) := by
                intro heq
                have := (trim_eq_iff _ _).1 heq 0
                change a₂ = b - a₁ at this
                omega
              rw [if_neg e2, Int.mul_zero]
            · have e1 : trim α₁ ≠ trim (c :: p.1) := by
                intro heq
                have := (trim_eq_iff _ _).1 heq 0
                exact hc1 this.symm
              rw [if_neg e1, Int.zero_mul]
  -- Now extend from single monomials to all RawPoly P, Q
  induction P with
  | nil =>
      simp only [polyMul, List.flatMap_nil, rawCoeff]
      symm
      exact listSumR_zero _ _ (fun p _ => Int.zero_mul _)
  | cons p₁ rest₁ ih₁ =>
      change rawCoeff (polyAdd (Q.map (fun q => (monMul p₁.1 q.1, p₁.2 * q.2))) (polyMul rest₁ Q)) β = _
      rw [rawCoeff_polyAdd, ih₁]
      have hhead : rawCoeff (Q.map (fun q => (monMul p₁.1 q.1, p₁.2 * q.2))) β =
          listSumR ((splitPairs β).map (fun p =>
            (if trim p₁.1 = trim p.1 then p₁.2 else 0) * rawCoeff Q p.2)) := by
        clear ih₁
        induction Q with
        | nil =>
            simp only [List.map_nil, rawCoeff]
            symm
            exact listSumR_zero _ _ (fun p _ => Int.mul_zero _)
        | cons q₁ rest₂ ih₂ =>
            simp only [List.map_cons, rawCoeff]
            rw [ih₂, hsingle p₁.1 q₁.1 p₁.2 q₁.2 β, ← listSumR_map_add]
            exact listSumR_congr _ _ _ (fun p _ => (Int.mul_add _ _ _).symm)
      rw [hhead, ← listSumR_map_add]
      exact listSumR_congr _ _ _ (fun p _ => (Int.add_mul _ _ _).symm)

-- Pullback lemmas (Part 2)
private theorem monPullbackCoeff_extend {R : Type} [CommRing R] (f : Nat → R) (α β : List Nat)
    {n : Nat} (hn : max α.length β.length ≤ n) :
    monPullbackCoeff f α β =
      finProd n (fun i =>
        if monExp α i ≤ monExp β i then powCoeff f (monExp α i) (monExp β i - monExp α i) else 0) := by
  unfold monPullbackCoeff
  symm
  refine finProd_extend hn _ (fun i hi _ => ?_)
  have h1 : monExp α i = 0 := monExp_of_length_le (by omega)
  have h2 : monExp β i = 0 := monExp_of_length_le (by omega)
  rw [h1, h2]
  simp only [Nat.le_refl, ite_true, Nat.sub_self, powCoeff]

private theorem monPullbackCoeff_strictId {R : Type} [CommRing R] (α β : List Nat) :
    monPullbackCoeff (strictId R) α β = if trim α = trim β then 1 else 0 := by
  unfold monPullbackCoeff
  by_cases heq : trim α = trim β
  · rw [if_pos heq]
    rw [finProd_congr (fun i _ => ?_)]
    · exact finProd_one _
    · have hi : monExp α i = monExp β i := (trim_eq_iff α β).1 heq i
      rw [hi, if_pos (Nat.le_refl _), Nat.sub_self, powCoeff_strictId, if_pos rfl]
  · rw [if_neg heq]
    have hex : ∃ i, monExp α i ≠ monExp β i := by
      -- Constructively find an index i < max α.length β.length where monExp α i ≠ monExp β i
      have hsearch : ∀ n, (∀ i, i < n → monExp α i = monExp β i) ∨ ∃ i, i < n ∧ monExp α i ≠ monExp β i := by
        intro n
        induction n with
        | zero => exact Or.inl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
        | succ n ih =>
            rcases ih with hall | ⟨i, hi, hne⟩
            · by_cases hcur : monExp α n = monExp β n
              · exact Or.inl (fun i hi => by
                  by_cases hin : i = n
                  · subst hin; exact hcur
                  · exact hall i (by omega))
              · exact Or.inr ⟨n, Nat.lt_succ_self n, hcur⟩
            · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hne⟩
      rcases hsearch (max α.length β.length) with hall | ⟨i, _, hne⟩
      · exfalso
        apply heq
        refine (trim_eq_iff α β).2 (fun i => ?_)
        by_cases hi : i < max α.length β.length
        · exact hall i hi
        · rw [monExp_of_length_le (by omega), monExp_of_length_le (by omega)]
      · exact ⟨i, hne⟩
    rcases hex with ⟨i0, hne0⟩
    have hi0_lt : i0 < max α.length β.length := by
      by_cases hlt : i0 < max α.length β.length
      · exact hlt
      · exfalso
        apply hne0
        rw [monExp_of_length_le (by omega), monExp_of_length_le (by omega)]
    have hzero_at : (if monExp α i0 ≤ monExp β i0 then
        powCoeff (strictId R) (monExp α i0) (monExp β i0 - monExp α i0) else 0) = 0 := by
      by_cases hle : monExp α i0 ≤ monExp β i0
      · rw [if_pos hle, powCoeff_strictId, if_neg (by omega)]
      · rw [if_neg hle]
    have hprod_zero : ∀ n (g : Nat → R), (∃ k, k < n ∧ g k = 0) → finProd n g = 0 := by
      intro n g
      induction n with
      | zero => rintro ⟨k, hk, _⟩; exact False.elim (Nat.not_lt_zero k hk)
      | succ n ih =>
          rintro ⟨k, hk, hgk⟩
          simp only [finProd]
          by_cases hkn : k = n
          · subst hkn; rw [hgk, mul_zero]
          · rw [ih ⟨k, by omega, hgk⟩, zero_mul]
    exact hprod_zero _ _ ⟨i0, hi0_lt, hzero_at⟩

private theorem polyPullbackCoeff_strictId {R : Type} [CommRing R] (P : RawPoly) (β : List Nat) :
    polyPullbackCoeff (strictId R) P β = (rawCoeff P β : R) := by
  induction P with
  | nil => simp only [polyPullbackCoeff, rawCoeff, intCast_zero_eq]
  | cons p rest ih =>
      simp only [polyPullbackCoeff, rawCoeff, intCast_add_eq, ih, monPullbackCoeff_strictId]
      congr 1
      by_cases h : trim p.1 = trim β
      · rw [if_pos h, if_pos h, mul_one]
      · rw [if_neg h, if_neg h, mul_zero, intCast_zero_eq]

private theorem polyPullbackCoeff_polyVar {R : Type} [CommRing R] (f : Nat → R) (i k : Nat) :
    polyPullbackCoeff f (polyVar i) (monPowVar i (k + 1)) = f k := by
  simp only [polyVar, polyPullbackCoeff, intCast_one_eq, one_mul, add_zero]
  have hlen1 : (monVar i).length = i + 1 := monPowVar_length i 1 (by omega)
  have hlen2 : (monPowVar i (k + 1)).length = i + 1 := monPowVar_length i (k + 1) (by omega)
  rw [monPullbackCoeff_extend f _ _ (n := i + 1) (by rw [hlen1, hlen2]; omega)]
  rw [finProd_eq_single (Nat.lt_succ_self i)]
  · rw [monExp_monVar, monExp_monPowVar, if_pos rfl, if_pos rfl, if_pos (by omega)]
    have : k + 1 - 1 = k := by omega
    rw [this, powCoeff_one]
  · intro j _ hne
    rw [monExp_monVar, monExp_monPowVar, if_neg hne, if_neg hne, if_pos (Nat.le_refl 0), Nat.sub_self]
    rfl

private theorem monPullbackCoeff_cons {R : Type} [CommRing R] (f : Nat → R)
    (a b : Nat) (l₁ l₂ : List Nat) :
    monPullbackCoeff f (a :: l₁) (b :: l₂) =
      (if a ≤ b then powCoeff f a (b - a) else 0) * monPullbackCoeff f l₁ l₂ := by
  unfold monPullbackCoeff
  simp only [List.length_cons]
  have hmax : max (l₁.length + 1) (l₂.length + 1) = max l₁.length l₂.length + 1 := by omega
  rw [hmax, finProd_succ_shift]
  rfl

private theorem monPullbackCoeff_trim_left {R : Type} [CommRing R] (f : Nat → R) (α β : List Nat) :
    monPullbackCoeff f (trim α) β = monPullbackCoeff f α β := by
  let N := max (max α.length (trim α).length) β.length
  rw [monPullbackCoeff_extend f (trim α) β (n := N) (by omega),
      monPullbackCoeff_extend f α β (n := N) (by omega)]
  refine finProd_congr (fun i _ => ?_)
  rw [monExp_trim]

private theorem monPullbackCoeff_monMul {R : Type} [CommRing R] (f : Nat → R)
    (α₁ α₂ β : List Nat) :
    monPullbackCoeff f (monMul α₁ α₂) β =
      listSumR ((splitPairs β).map (fun p =>
        monPullbackCoeff f α₁ p.1 * monPullbackCoeff f α₂ p.2)) := by
  unfold monMul
  rw [monPullbackCoeff_trim_left]
  induction β generalizing α₁ α₂ with
  | nil =>
      simp only [splitPairs, List.map_cons, List.map_nil, listSumR, add_zero]
      let N := max α₁.length α₂.length
      have hlen : (monMulRaw α₁ α₂).length ≤ N := by
        show (monMulRaw α₁ α₂).length ≤ max α₁.length α₂.length
        clear N
        induction α₁ generalizing α₂ with
        | nil => simp only [monMulRaw]; omega
        | cons a l₁ ih =>
            cases α₂ with
            | nil => simp only [monMulRaw]; omega
            | cons b l₂ =>
                simp only [monMulRaw, List.length_cons]
                have := ih l₂
                omega
      rw [monPullbackCoeff_extend f (monMulRaw α₁ α₂) [] (n := N) (by simp only [List.length_nil]; omega),
          monPullbackCoeff_extend f α₁ [] (n := N) (by simp only [List.length_nil]; omega),
          monPullbackCoeff_extend f α₂ [] (n := N) (by simp only [List.length_nil]; omega)]
      have hprod_mul : ∀ n (g₁ g₂ : Nat → R), finProd n (fun i => g₁ i * g₂ i) = finProd n g₁ * finProd n g₂ := by
        intro n g₁ g₂
        induction n with
        | zero => simp only [finProd, mul_one]
        | succ n ih =>
            simp only [finProd, ih]
            calc (finProd n g₁ * finProd n g₂) * (g₁ n * g₂ n)
                = finProd n g₁ * (finProd n g₂ * (g₁ n * g₂ n)) := mul_assoc _ _ _
              _ = finProd n g₁ * (g₁ n * (finProd n g₂ * g₂ n)) := by
                  rw [← mul_assoc (finProd n g₂), mul_comm (finProd n g₂) (g₁ n), mul_assoc (g₁ n)]
              _ = (finProd n g₁ * g₁ n) * (finProd n g₂ * g₂ n) := (mul_assoc _ _ _).symm
      rw [← hprod_mul]
      refine finProd_congr (fun i _ => ?_)
      rw [monExp_monMulRaw, monExp_nil]
      by_cases h1 : monExp α₁ i = 0
      · by_cases h2 : monExp α₂ i = 0
        · rw [h1, h2]; simp only [Nat.add_zero, Nat.le_refl, ite_true, Nat.sub_self, powCoeff, mul_one]
        · rw [h1, Nat.zero_add, if_neg (by omega), if_pos (Nat.le_refl 0), mul_zero]
      · rw [if_neg (by omega), if_neg (by omega), zero_mul]
  | cons b l ih =>
      simp only [splitPairs, List.map_flatMap, listSumR_flatMap, List.map_map]
      rw [listSumR_range]
      let a₁ := monExp α₁ 0
      let a₂ := monExp α₂ 0
      let t₁ := α₁.tail
      let t₂ := α₂.tail
      have hα₁ : monPullbackCoeff f α₁ = monPullbackCoeff f (a₁ :: t₁) := by
        funext γ
        have ht : trim α₁ = trim (a₁ :: t₁) := (trim_eq_iff _ _).2 (fun i => by
          cases α₁ with
          | nil => cases i <;> rfl
          | cons _ _ => rfl)
        rw [← monPullbackCoeff_trim_left, ht, monPullbackCoeff_trim_left]
      have hα₂ : monPullbackCoeff f α₂ = monPullbackCoeff f (a₂ :: t₂) := by
        funext γ
        have ht : trim α₂ = trim (a₂ :: t₂) := (trim_eq_iff _ _).2 (fun i => by
          cases α₂ with
          | nil => cases i <;> rfl
          | cons _ _ => rfl)
        rw [← monPullbackCoeff_trim_left, ht, monPullbackCoeff_trim_left]
      have hmul_eq : monPullbackCoeff f (monMulRaw α₁ α₂) (b :: l) =
          monPullbackCoeff f ((a₁ + a₂) :: monMulRaw t₁ t₂) (b :: l) := by
        have ht : trim (monMulRaw α₁ α₂) = trim ((a₁ + a₂) :: monMulRaw t₁ t₂) :=
          (trim_eq_iff _ _).2 (fun i => by
            rw [monExp_monMulRaw]
            cases i with
            | zero => rfl
            | succ i =>
                rw [monExp_cons_succ, monExp_monMulRaw]
                cases α₁ <;> cases α₂ <;> rfl)
        rw [← monPullbackCoeff_trim_left, ht, monPullbackCoeff_trim_left]
      rw [hmul_eq, monPullbackCoeff_cons, hα₁, hα₂]
      have hfactor : finSum (b + 1) (fun c =>
          listSumR ((splitPairs l).map (fun p =>
            monPullbackCoeff f (a₁ :: t₁) (c :: p.1) * monPullbackCoeff f (a₂ :: t₂) ((b - c) :: p.2)))) =
          finSum (b + 1) (fun c =>
            ((if a₁ ≤ c then powCoeff f a₁ (c - a₁) else 0) *
             (if a₂ ≤ b - c then powCoeff f a₂ (b - c - a₂) else 0)) *
            listSumR ((splitPairs l).map (fun p =>
              monPullbackCoeff f t₁ p.1 * monPullbackCoeff f t₂ p.2))) := by
        refine finSum_congr (fun c _ => ?_)
        rw [listSumR_mul_left, List.map_map]
        refine listSumR_congr _ _ _ (fun p _ => ?_)
        rw [monPullbackCoeff_cons, monPullbackCoeff_cons]
        calc ((if a₁ ≤ c then powCoeff f a₁ (c - a₁) else 0) * monPullbackCoeff f t₁ p.1) *
              ((if a₂ ≤ b - c then powCoeff f a₂ (b - c - a₂) else 0) * monPullbackCoeff f t₂ p.2)
            = (if a₁ ≤ c then powCoeff f a₁ (c - a₁) else 0) *
              (monPullbackCoeff f t₁ p.1 * ((if a₂ ≤ b - c then powCoeff f a₂ (b - c - a₂) else 0) *
                monPullbackCoeff f t₂ p.2)) := mul_assoc _ _ _
          _ = (if a₁ ≤ c then powCoeff f a₁ (c - a₁) else 0) *
              ((if a₂ ≤ b - c then powCoeff f a₂ (b - c - a₂) else 0) *
                (monPullbackCoeff f t₁ p.1 * monPullbackCoeff f t₂ p.2)) := by
              rw [← mul_assoc (monPullbackCoeff f t₁ p.1), mul_comm (monPullbackCoeff f t₁ p.1), mul_assoc]
          _ = ((if a₁ ≤ c then powCoeff f a₁ (c - a₁) else 0) *
                (if a₂ ≤ b - c then powCoeff f a₂ (b - c - a₂) else 0)) *
              (monPullbackCoeff f t₁ p.1 * monPullbackCoeff f t₂ p.2) := (mul_assoc _ _ _).symm
      simp only [Function.comp_def]
      rw [hfactor, ← finSum_mul_right, ← ih t₁ t₂]
      congr 1
      -- 1D Cauchy product identity for powCoeff
      by_cases hle : a₁ + a₂ ≤ b
      · rw [if_pos hle, powCoeff_add]
        -- Shift sum index c = a₁ + j for j = 0 .. b - (a₁ + a₂)
        have hshift : finSum (b + 1) (fun c =>
            (if a₁ ≤ c then powCoeff f a₁ (c - a₁) else 0) *
            (if a₂ ≤ b - c then powCoeff f a₂ (b - c - a₂) else 0)) =
            finSum (b - (a₁ + a₂) + 1) (fun j => powCoeff f a₁ j * powCoeff f a₂ (b - (a₁ + a₂) - j)) := by
          -- Split off c < a₁ and c > b - a₂
          have hsplit : ∀ (m k : Nat) (g : Nat → R),
              finSum (m + k) g = finSum m g + finSum k (fun j => g (m + j)) := by
            intro m k g
            induction k with
            | zero => simp only [Nat.add_zero, finSum, add_zero]
            | succ k ihk =>
                rw [Nat.add_succ]
                simp only [finSum, ihk, add_assoc]
          have hdecomp : b + 1 = a₁ + ((b - (a₁ + a₂) + 1) + a₂) := by omega
          rw [hdecomp, hsplit a₁ ((b - (a₁ + a₂) + 1) + a₂)]
          have hleft : finSum a₁ (fun c =>
              (if a₁ ≤ c then powCoeff f a₁ (c - a₁) else 0) *
              (if a₂ ≤ b - c then powCoeff f a₂ (b - c - a₂) else 0)) = 0 := by
            rw [finSum_congr (fun c hc => by rw [if_neg (by omega), zero_mul])]
            exact finSum_zero a₁
          rw [hleft, zero_add, hsplit (b - (a₁ + a₂) + 1) a₂]
          have hright : finSum a₂ (fun j =>
              (if a₁ ≤ a₁ + (b - (a₁ + a₂) + 1 + j) then powCoeff f a₁ (a₁ + (b - (a₁ + a₂) + 1 + j) - a₁) else 0) *
              (if a₂ ≤ b - (a₁ + (b - (a₁ + a₂) + 1 + j)) then powCoeff f a₂ (b - (a₁ + (b - (a₁ + a₂) + 1 + j)) - a₂) else 0)) = 0 := by
            rw [finSum_congr (fun j _ => by rw [if_pos (by omega), if_neg (by omega), mul_zero])]
            exact finSum_zero a₂
          rw [hright, add_zero]
          refine finSum_congr (fun j hj => ?_)
          rw [if_pos (by omega), if_pos (by omega)]
          have e1 : a₁ + j - a₁ = j := by omega
          have e2 : b - (a₁ + j) - a₂ = b - (a₁ + a₂) - j := by omega
          rw [e1, e2]
        exact hshift.symm
      · rw [if_neg hle]
        symm
        rw [finSum_congr (fun c _ => ?_)]
        · exact finSum_zero (b + 1)
        · by_cases h1 : a₁ ≤ c
          · rw [if_pos h1, if_neg (by omega), mul_zero]
          · rw [if_neg h1, zero_mul]

-- ============================================================================
-- Universal Polynomial Ring InfPoly = Z[b_1, b_2, ...] (Pure Constructive CommRing)
-- ============================================================================

private def InfPoly : Type := Quot PolyEq

private def infMk (P : RawPoly) : InfPoly := Quot.mk PolyEq P

private def infCoeff (q : InfPoly) (m : List Nat) : Int :=
  Quot.lift (fun P => rawCoeff P m) (fun _ _ h => h m) q

private theorem infPoly_ext {q₁ q₂ : InfPoly} (h : ∀ m, infCoeff q₁ m = infCoeff q₂ m) :
    q₁ = q₂ :=
  Quot.inductionOn q₁ (fun _ => Quot.inductionOn q₂ (fun _ h' => Quot.sound h')) h

private def infAdd : InfPoly → InfPoly → InfPoly :=
  Quot.lift
    (fun P => Quot.lift (fun Q => infMk (polyAdd P Q))
      (fun _ _ h => Quot.sound (fun m => by rw [rawCoeff_polyAdd, rawCoeff_polyAdd, h m])))
    (fun _ _ h => funext fun q => Quot.inductionOn q (fun Q =>
      Quot.sound (fun m => by rw [rawCoeff_polyAdd, rawCoeff_polyAdd, h m])))

private def infNeg : InfPoly → InfPoly :=
  Quot.lift (fun P => infMk (polyNeg P))
    (fun _ _ h => Quot.sound (fun m => by rw [rawCoeff_polyNeg, rawCoeff_polyNeg, h m]))

private def infMul : InfPoly → InfPoly → InfPoly :=
  Quot.lift
    (fun P => Quot.lift (fun Q => infMk (polyMul P Q))
      (fun _ _ h => Quot.sound (fun m => by
        rw [rawCoeff_polyMul_splitPairs, rawCoeff_polyMul_splitPairs]
        exact listSumR_congr _ _ _ (fun p _ => by rw [h p.2]))))
    (fun _ _ h => funext fun q => Quot.inductionOn q (fun Q =>
      Quot.sound (fun m => by
        rw [rawCoeff_polyMul_splitPairs, rawCoeff_polyMul_splitPairs]
        exact listSumR_congr _ _ _ (fun p _ => by rw [h p.1]))))

private def infSmul (c : Int) : InfPoly → InfPoly :=
  Quot.lift (fun P => infMk (polySmul c P))
    (fun _ _ h => Quot.sound (fun m => by rw [rawCoeff_polySmul, rawCoeff_polySmul, h m]))

private theorem infCoeff_add (q₁ q₂ : InfPoly) (m : List Nat) :
    infCoeff (infAdd q₁ q₂) m = infCoeff q₁ m + infCoeff q₂ m :=
  Quot.inductionOn q₁ (fun P₁ => Quot.inductionOn q₂ (fun P₂ => rawCoeff_polyAdd P₁ P₂ m))

private theorem infCoeff_neg (q : InfPoly) (m : List Nat) :
    infCoeff (infNeg q) m = -infCoeff q m :=
  Quot.inductionOn q (fun P => rawCoeff_polyNeg P m)

private theorem infCoeff_smul (c : Int) (q : InfPoly) (m : List Nat) :
    infCoeff (infSmul c q) m = c * infCoeff q m :=
  Quot.inductionOn q (fun P => rawCoeff_polySmul c P m)

private theorem infCoeff_mul (q₁ q₂ : InfPoly) (m : List Nat) :
    infCoeff (infMul q₁ q₂) m =
      listSumR ((splitPairs m).map (fun p => infCoeff q₁ p.1 * infCoeff q₂ p.2)) :=
  Quot.inductionOn q₁ (fun P₁ => Quot.inductionOn q₂ (fun P₂ => rawCoeff_polyMul_splitPairs P₁ P₂ m))

private theorem infCoeff_trim (q : InfPoly) (m : List Nat) :
    infCoeff q (trim m) = infCoeff q m :=
  Quot.inductionOn q (fun P => rawCoeff_trim P m)

private theorem infMul_comm (q₁ q₂ : InfPoly) : infMul q₁ q₂ = infMul q₂ q₁ := by
  refine Quot.inductionOn q₁ (fun P₁ => Quot.inductionOn q₂ (fun P₂ => ?_))
  apply infPoly_ext
  intro m
  change rawCoeff (polyMul P₁ P₂) m = rawCoeff (polyMul P₂ P₁) m
  induction P₁ with
  | nil =>
      simp only [polyMul, List.flatMap_nil, rawCoeff]
      symm
      induction P₂ with
      | nil => rfl
      | cons q rest ih => simp only [List.flatMap_cons, List.map_nil, List.nil_append]; exact ih
  | cons p rest ih =>
      change rawCoeff (polyAdd (P₂.map (fun q => (monMul p.1 q.1, p.2 * q.2))) (polyMul rest P₂)) m =
        rawCoeff (P₂.flatMap (fun q => (monMul q.1 p.1, q.2 * p.2) :: rest.map (fun r => (monMul q.1 r.1, q.2 * r.2)))) m
      rw [rawCoeff_polyAdd, ih]
      clear ih
      induction P₂ with
      | nil => simp only [List.map_nil, List.flatMap_nil, polyMul, rawCoeff, Int.zero_add]
      | cons q rest₂ ih₂ =>
          simp only [List.map_cons, List.flatMap_cons, rawCoeff]
          change (if trim (monMul p.1 q.1) = trim m then p.2 * q.2 else 0) +
              rawCoeff (rest₂.map (fun q => (monMul p.1 q.1, p.2 * q.2))) m +
              rawCoeff (polyAdd (rest.map (fun r => (monMul q.1 r.1, q.2 * r.2))) (polyMul rest₂ rest)) m =
            (if trim (monMul q.1 p.1) = trim m then q.2 * p.2 else 0) +
              rawCoeff (polyAdd (rest.map (fun r => (monMul q.1 r.1, q.2 * r.2)))
                (rest₂.flatMap (fun q => (monMul q.1 p.1, q.2 * p.2) :: rest.map (fun r => (monMul q.1 r.1, q.2 * r.2))))) m
          rw [rawCoeff_polyAdd, rawCoeff_polyAdd, ← ih₂, monMul_comm p.1 q.1, Int.mul_comm p.2 q.2]
          omega

private theorem infMul_left_distrib (q₁ q₂ q₃ : InfPoly) :
    infMul q₁ (infAdd q₂ q₃) = infAdd (infMul q₁ q₂) (infMul q₁ q₃) := by
  apply infPoly_ext
  intro m
  rw [infCoeff_mul, infCoeff_add, infCoeff_mul, infCoeff_mul, ← listSumR_map_add]
  exact listSumR_congr _ _ _ (fun p _ => by rw [infCoeff_add, Int.mul_add])

private theorem infMul_assoc (q₁ q₂ q₃ : InfPoly) :
    infMul (infMul q₁ q₂) q₃ = infMul q₁ (infMul q₂ q₃) := by
  refine Quot.inductionOn q₁ (fun P₁ => Quot.inductionOn q₂ (fun P₂ => Quot.inductionOn q₃ (fun P₃ => ?_)))
  apply infPoly_ext
  intro m
  change rawCoeff (polyMul (polyMul P₁ P₂) P₃) m = rawCoeff (polyMul P₁ (polyMul P₂ P₃)) m
  induction P₁ with
  | nil => rfl
  | cons p₁ rest₁ ih₁ =>
      change rawCoeff (polyMul (polyAdd (P₂.map (fun p₂ => (monMul p₁.1 p₂.1, p₁.2 * p₂.2))) (polyMul rest₁ P₂)) P₃) m =
        rawCoeff (polyAdd ((polyMul P₂ P₃).map (fun q => (monMul p₁.1 q.1, p₁.2 * q.2))) (polyMul rest₁ (polyMul P₂ P₃))) m
      have hdist : ∀ A B C : RawPoly,
          rawCoeff (polyMul (polyAdd A B) C) m = rawCoeff (polyMul A C) m + rawCoeff (polyMul B C) m := by
        intro A B C
        unfold polyMul polyAdd
        rw [List.flatMap_append]
        exact rawCoeff_polyAdd _ _ m
      rw [hdist, rawCoeff_polyAdd, ih₁]
      congr 1
      clear ih₁ hdist
      induction P₂ with
      | nil => rfl
      | cons p₂ rest₂ ih₂ =>
          have hmap_append : ∀ A B : RawPoly,
              (polyAdd A B).map (fun q => (monMul p₁.1 q.1, p₁.2 * q.2)) =
              polyAdd (A.map (fun q => (monMul p₁.1 q.1, p₁.2 * q.2)))
                (B.map (fun q => (monMul p₁.1 q.1, p₁.2 * q.2))) :=
            fun _ _ => List.map_append
          change rawCoeff (polyAdd (P₃.map (fun p₃ => (monMul (monMul p₁.1 p₂.1) p₃.1, p₁.2 * p₂.2 * p₃.2)))
              (polyMul (rest₂.map (fun p₂ => (monMul p₁.1 p₂.1, p₁.2 * p₂.2))) P₃)) m =
            rawCoeff ((polyAdd (P₃.map (fun p₃ => (monMul p₂.1 p₃.1, p₂.2 * p₃.2)))
              (polyMul rest₂ P₃)).map (fun q => (monMul p₁.1 q.1, p₁.2 * q.2))) m
          rw [hmap_append]
          rw [rawCoeff_polyAdd, rawCoeff_polyAdd, ih₂]
          congr 1
          rw [List.map_map]
          have hmap : P₃.map (fun p₃ => (monMul (monMul p₁.1 p₂.1) p₃.1, p₁.2 * p₂.2 * p₃.2)) =
              P₃.map ((fun q => (monMul p₁.1 q.1, p₁.2 * q.2)) ∘ (fun p₃ => (monMul p₂.1 p₃.1, p₂.2 * p₃.2))) := by
            congr 1
            funext p₃
            simp only [Function.comp, monMul_assoc, Int.mul_assoc]
          rw [hmap]

private theorem infMul_one_left (q : InfPoly) : infMul (infMk [([], 1)]) q = q := by
  refine Quot.inductionOn q (fun Q => ?_)
  apply infPoly_ext
  intro m
  change rawCoeff (Q.map (fun p => (monMul [] p.1, 1 * p.2)) ++ []) m = rawCoeff Q m
  rw [List.append_nil]
  induction Q with
  | nil => rfl
  | cons p rest ih =>
      change (if trim (monMul [] p.1) = trim m then 1 * p.2 else 0) + rawCoeff (rest.map (fun p => (monMul [] p.1, 1 * p.2))) m = (if trim p.1 = trim m then p.2 else 0) + rawCoeff rest m
      rw [monMul_nil_left, trim_idem, Int.one_mul, ih]

end MonomialAndPoly

local instance infPolyCommRing : CommRing InfPoly where
  add := infAdd
  add_assoc := fun a b c => infPoly_ext (fun m => by
    change infCoeff (infAdd (infAdd a b) c) m = infCoeff (infAdd a (infAdd b c)) m
    simp only [infCoeff_add, Int.add_assoc])
  zero := infMk polyZero
  zero_add := fun a => infPoly_ext (fun m => by
    change infCoeff (infAdd (infMk polyZero) a) m = infCoeff a m
    rw [infCoeff_add]; exact Int.zero_add _)
  add_zero := fun a => infPoly_ext (fun m => by
    change infCoeff (infAdd a (infMk polyZero)) m = infCoeff a m
    rw [infCoeff_add]; exact Int.add_zero _)
  nsmul := fun n a => infSmul (n : Int) a
  nsmul_zero := fun a => infPoly_ext (fun m => by
    change infCoeff (infSmul (0 : Int) a) m = 0
    rw [infCoeff_smul]; exact Int.zero_mul _)
  nsmul_succ := fun n a => infPoly_ext (fun m => by
    change infCoeff (infSmul ((n + 1 : Nat) : Int) a) m = infCoeff (infAdd (infSmul (n : Int) a) a) m
    rw [infCoeff_smul, infCoeff_add, infCoeff_smul, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul])
  neg := infNeg
  zsmul := fun n a => infSmul n a
  zsmul_zero' := fun a => infPoly_ext (fun m => by
    change infCoeff (infSmul 0 a) m = 0
    rw [infCoeff_smul]; exact Int.zero_mul _)
  zsmul_succ' := fun n a => infPoly_ext (fun m => by
    change infCoeff (infSmul ((n.succ : Nat) : Int) a) m = infCoeff (infAdd (infSmul (n : Int) a) a) m
    rw [infCoeff_smul, infCoeff_add, infCoeff_smul, Int.natCast_succ, Int.add_mul, Int.one_mul])
  zsmul_neg' := fun n a => infPoly_ext (fun m => by
    change infCoeff (infSmul (Int.negSucc n) a) m = infCoeff (infNeg (infSmul ((n.succ : Nat) : Int) a)) m
    rw [infCoeff_smul, infCoeff_neg, infCoeff_smul, Int.negSucc_eq, Int.neg_mul, Int.natCast_succ])
  neg_add_cancel := fun a => infPoly_ext (fun m => by
    change infCoeff (infAdd (infNeg a) a) m = 0
    rw [infCoeff_add, infCoeff_neg]; exact Int.add_left_neg _)
  add_comm := fun a b => infPoly_ext (fun m => by
    change infCoeff (infAdd a b) m = infCoeff (infAdd b a) m
    rw [infCoeff_add, infCoeff_add, Int.add_comm])
  mul := infMul
  left_distrib := infMul_left_distrib
  right_distrib := fun a b c => by
    change infMul (infAdd a b) c = infAdd (infMul a c) (infMul b c)
    rw [infMul_comm, infMul_left_distrib, infMul_comm c a, infMul_comm c b]
  zero_mul := fun a => infPoly_ext (fun m => by
    change infCoeff (infMul (infMk polyZero) a) m = 0
    rw [infCoeff_mul]
    exact listSumR_zero _ _ (fun p _ => Int.zero_mul _))
  mul_zero := fun a => infPoly_ext (fun m => by
    change infCoeff (infMul a (infMk polyZero)) m = 0
    rw [infCoeff_mul]
    exact listSumR_zero _ _ (fun p _ => Int.mul_zero _))
  mul_assoc := infMul_assoc
  one := infMk [([], 1)]
  one_mul := infMul_one_left
  mul_one := fun a => (infMul_comm a _).trans (infMul_one_left a)
  mul_comm := infMul_comm


-- ============================================================================
-- Section 4: Universal Series uSeries, Evaluation Homomorphism, and sOp
-- ============================================================================

section LandweberNovikov

private def uSeries : Nat → InfPoly
  | 0 => 1
  | j + 1 => infMk (polyVar j)

private theorem uSeries_zero : uSeries 0 = 1 := rfl

private theorem infCoeff_one (m : List Nat) :
    infCoeff (1 : InfPoly) m = if trim m = [] then 1 else 0 := by
  change (if [] = trim m then (1 : Int) else 0) + 0 = _
  rw [Int.add_zero]
  by_cases h : trim m = []
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

private theorem infCoeff_zero (m : List Nat) : infCoeff (0 : InfPoly) m = 0 := rfl

private theorem infCoeff_mk_single (α : List Nat) (c : Int) (m : List Nat) :
    infCoeff (infMk [(α, c)]) m = if trim α = trim m then c else 0 :=
  rawCoeff_single α c m

private theorem infCoeff_add_op (q₁ q₂ : InfPoly) (m : List Nat) :
    infCoeff (q₁ + q₂) m = infCoeff q₁ m + infCoeff q₂ m :=
  infCoeff_add q₁ q₂ m

private theorem infCoeff_mul_op (q₁ q₂ : InfPoly) (m : List Nat) :
    infCoeff (q₁ * q₂) m =
      listSumR ((splitPairs m).map (fun p => infCoeff q₁ p.1 * infCoeff q₂ p.2)) :=
  infCoeff_mul q₁ q₂ m

private theorem infCoeff_finSum (n : Nat) (g : Nat → InfPoly) (m : List Nat) :
    infCoeff (finSum n g) m = finSum n (fun i => infCoeff (g i) m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum, infCoeff_add_op, ih]

private theorem infCoeff_listSumR (l : List InfPoly) (m : List Nat) :
    infCoeff (listSumR l) m = listSumR (l.map (fun q => infCoeff q m)) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
      simp only [List.map_cons, listSumR, infCoeff_add_op, ih]

private theorem infCoeff_intCast (c : Int) (m : List Nat) :
    infCoeff (c : InfPoly) m = if trim m = [] then c else 0 := by
  have hnat : ∀ n : Nat, infCoeff (n : InfPoly) m = if trim m = [] then (n : Int) else 0 := by
    intro n
    induction n with
    | zero =>
        rw [natCast_zero_eq, infCoeff_zero]
        by_cases h : trim m = [] <;> simp [h]
    | succ n ih =>
        rw [natCast_succ_eq, infCoeff_add_op, ih, infCoeff_one]
        by_cases h : trim m = []
        · rw [if_pos h, if_pos h, if_pos h]; omega
        · rw [if_neg h, if_neg h, if_neg h]; rfl
  cases c with
  | ofNat n =>
      rw [intCast_ofNat_eq]
      exact hnat n
  | negSucc n =>
      rw [intCast_negSucc_eq]
      change infCoeff (infNeg ((n + 1 : Nat) : InfPoly)) m = _
      rw [infCoeff_neg, hnat (n + 1)]
      by_cases h : trim m = []
      · rw [if_pos h, if_pos h, Int.negSucc_eq]; omega
      · rw [if_neg h, if_neg h, Int.neg_zero]

private theorem infMk_single_mul (α β : List Nat) (c d : Int) :
    infMk [(α, c)] * infMk [(β, d)] = infMk [(monMul α β, c * d)] := by
  apply infPoly_ext
  intro m
  change rawCoeff [(monMul α β, c * d)] m = rawCoeff [(monMul α β, c * d)] m
  rfl

private theorem infMk_polyVar_pow (j e : Nat) :
    (infMk (polyVar j)) ^ e = infMk [(monPowVar j e, 1)] := by
  induction e with
  | zero =>
      rw [pow_zero]
      rfl
  | succ e ih =>
      rw [pow_succ, ih]
      unfold polyVar
      rw [infMk_single_mul, Int.one_mul]
      apply infPoly_ext
      intro m
      rw [infCoeff_mk_single, infCoeff_mk_single]
      have hm : trim (monMul (monPowVar j e) (monVar j)) = trim (monPowVar j (e + 1)) :=
        (trim_eq_iff _ _).2 (fun i => by
          rw [monExp_monMul, monExp_monPowVar, monExp_monVar, monExp_monPowVar]
          by_cases h : i = j
          · subst h; simp only [ite_true]
          · simp only [if_neg h])
      rw [hm]

private theorem evalMon_trim {R : Type} [CommRing R] (f : Nat → R) (ω : List Nat) :
    evalMon f (trim ω) = evalMon f ω := by
  unfold evalMon
  have hle : (trim ω).length ≤ ω.length := trim_length_le ω
  rw [finProd_extend hle (fun j => f (j + 1) ^ monExp ω j) (fun j hj _ => by
    have h0 : monExp ω j = 0 := by
      rw [← monExp_trim ω j]
      exact monExp_of_length_le hj
    rw [h0, pow_zero])]
  exact finProd_congr (fun j _ => by rw [monExp_trim])

private theorem evalMon_extend {R : Type} [CommRing R] (f : Nat → R) (ω : List Nat)
    {n : Nat} (hn : ω.length ≤ n) :
    evalMon f ω = finProd n (fun j => f (j + 1) ^ monExp ω j) := by
  unfold evalMon
  symm
  refine finProd_extend hn _ (fun j hj _ => ?_)
  rw [monExp_of_length_le hj, pow_zero]

private theorem evalMon_monMul {R : Type} [CommRing R] (f : Nat → R) (ω₁ ω₂ : List Nat) :
    evalMon f (monMul ω₁ ω₂) = evalMon f ω₁ * evalMon f ω₂ := by
  let N := max (max ω₁.length ω₂.length) (monMul ω₁ ω₂).length
  rw [evalMon_extend f (monMul ω₁ ω₂) (n := N) (by omega),
      evalMon_extend f ω₁ (n := N) (by omega),
      evalMon_extend f ω₂ (n := N) (by omega)]
  have hprod_mul : ∀ n (g₁ g₂ : Nat → R), finProd n (fun i => g₁ i * g₂ i) = finProd n g₁ * finProd n g₂ := by
    intro n g₁ g₂
    induction n with
    | zero => simp only [finProd, mul_one]
    | succ n ih =>
        simp only [finProd, ih]
        calc (finProd n g₁ * finProd n g₂) * (g₁ n * g₂ n)
            = finProd n g₁ * (finProd n g₂ * (g₁ n * g₂ n)) := mul_assoc _ _ _
          _ = finProd n g₁ * (g₁ n * (finProd n g₂ * g₂ n)) := by
              rw [← mul_assoc (finProd n g₂), mul_comm (finProd n g₂) (g₁ n), mul_assoc (g₁ n)]
          _ = (finProd n g₁ * g₁ n) * (finProd n g₂ * g₂ n) := (mul_assoc _ _ _).symm
  rw [← hprod_mul]
  refine finProd_congr (fun j _ => ?_)
  rw [monExp_monMul, pow_add]

private theorem evalMon_uSeries (ω : List Nat) :
    evalMon uSeries ω = infMk [(trim ω, 1)] := by
  unfold evalMon
  have h : ∀ n, finProd n (fun j => (uSeries (j + 1)) ^ monExp ω j) =
      infMk [(List.ofFn (fun i : Fin n => monExp ω i.val), 1)] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [finProd, ih]
        change infMk [(List.ofFn (fun i : Fin n => monExp ω i.val), 1)] * (infMk (polyVar n)) ^ monExp ω n = _
        rw [infMk_polyVar_pow, infMk_single_mul, Int.one_mul]
        apply infPoly_ext
        intro m
        rw [infCoeff_mk_single, infCoeff_mk_single]
        have ht : trim (monMul (List.ofFn (fun i : Fin n => monExp ω i.val)) (monPowVar n (monExp ω n))) =
            trim (List.ofFn (fun i : Fin (n + 1) => monExp ω i.val)) := by
          refine (trim_eq_iff _ _).2 (fun j => ?_)
          rw [monExp_monMul, monExp_monPowVar]
          have hget : ∀ (k : Nat) (j : Nat),
              monExp (List.ofFn (fun i : Fin k => monExp ω i.val)) j =
              if j < k then monExp ω j else 0 := by
            intro k j
            change (List.ofFn (fun i : Fin k => monExp ω i.val)).getD j 0 = if j < k then monExp ω j else 0
            rw [List.getD_eq_getElem?_getD]
            by_cases hlt : j < k
            · rw [if_pos hlt]
              have hlen : j < (List.ofFn (fun i : Fin k => monExp ω i.val)).length := by
                rw [List.length_ofFn]; exact hlt
              rw [List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn]
            · rw [if_neg hlt]
              have hge : (List.ofFn (fun i : Fin k => monExp ω i.val)).length ≤ j := by
                rw [List.length_ofFn]; omega
              rw [List.getElem?_eq_none hge, Option.getD_none]
          rw [hget n j, hget (n + 1) j]
          by_cases hlt : j < n
          · rw [if_pos hlt, if_neg (by omega), if_pos (by omega), Nat.add_zero]
          · by_cases heq : j = n
            · subst heq; rw [if_neg (by omega), if_pos rfl, if_pos (Nat.lt_succ_self _), Nat.zero_add]
            · rw [if_neg hlt, if_neg heq, if_neg (by omega)]
        rw [ht]
  rw [h ω.length]
  apply infPoly_ext
  intro m
  rw [infCoeff_mk_single, infCoeff_mk_single]
  have ht : trim (List.ofFn (fun i : Fin ω.length => monExp ω i.val)) = trim ω := by
    refine (trim_eq_iff _ _).2 (fun j => ?_)
    change (List.ofFn (fun i : Fin ω.length => monExp ω i.val)).getD j 0 = monExp ω j
    rw [List.getD_eq_getElem?_getD]
    by_cases hlt : j < ω.length
    · have hlen : j < (List.ofFn (fun i : Fin ω.length => monExp ω i.val)).length := by
        rw [List.length_ofFn]; exact hlt
      rw [List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn]
    · have hge : (List.ofFn (fun i : Fin ω.length => monExp ω i.val)).length ≤ j := by
        rw [List.length_ofFn]; omega
      rw [List.getElem?_eq_none hge, Option.getD_none, monExp_of_length_le (by omega)]
  rw [ht, trim_idem]

-- Homogeneous weight predicate on InfPoly
private def IsHomogWeight (q : InfPoly) (W : Nat) : Prop :=
  ∀ ω : List Nat, omegaWeight ω ≠ W → infCoeff q ω = 0

private theorem isHomogWeight_zero (W : Nat) : IsHomogWeight 0 W :=
  fun _ _ => rfl

private theorem isHomogWeight_add {q₁ q₂ : InfPoly} {W : Nat}
    (h1 : IsHomogWeight q₁ W) (h2 : IsHomogWeight q₂ W) : IsHomogWeight (q₁ + q₂) W := by
  intro ω hne
  rw [infCoeff_add_op, h1 ω hne, h2 ω hne, Int.add_zero]

private theorem isHomogWeight_finSum {n W : Nat} {g : Nat → InfPoly}
    (h : ∀ i, i < n → IsHomogWeight (g i) W) : IsHomogWeight (finSum n g) W := by
  intro ω hne
  rw [infCoeff_finSum, finSum_congr (fun i hi => h i hi ω hne)]
  exact finSum_zero n

private theorem isHomogWeight_mul {q₁ q₂ : InfPoly} {W₁ W₂ : Nat}
    (h1 : IsHomogWeight q₁ W₁) (h2 : IsHomogWeight q₂ W₂) : IsHomogWeight (q₁ * q₂) (W₁ + W₂) := by
  intro ω hne
  rw [infCoeff_mul_op]
  refine listSumR_zero _ _ (fun p hp => ?_)
  have hsum : omegaWeight p.1 + omegaWeight p.2 = omegaWeight ω := by
    have := splitPairs_sum_eq hp
    unfold omegaWeight
    rw [← omegaWeightAux_monMulRaw, this]
  by_cases hc1 : omegaWeight p.1 = W₁
  · have hc2 : omegaWeight p.2 ≠ W₂ := by omega
    rw [h2 p.2 hc2, Int.mul_zero]
  · rw [h1 p.1 hc1, Int.zero_mul]

private theorem isHomogWeight_uSeries (k : Nat) : IsHomogWeight (uSeries k) k := by
  cases k with
  | zero =>
      intro ω hne
      rw [uSeries_zero, infCoeff_one]
      have hne0 : trim ω ≠ [] := by
        intro h0
        apply hne
        rw [← omegaWeight_trim, h0]; rfl
      rw [if_neg hne0]
  | succ j =>
      intro ω hne
      change infCoeff (infMk [(monVar j, 1)]) ω = 0
      rw [infCoeff_mk_single]
      have hne' : trim (monVar j) ≠ trim ω := by
        intro heq
        apply hne
        rw [← omegaWeight_trim, ← heq, omegaWeight_trim]
        unfold monVar
        rw [omegaWeight_monPowVar, Nat.mul_one]
      rw [if_neg hne']

private theorem isHomogWeight_powCoeff_uSeries (a d : Nat) :
    IsHomogWeight (powCoeff uSeries a d) d := by
  induction a generalizing d with
  | zero =>
      cases d with
      | zero => exact isHomogWeight_uSeries 0
      | succ d => exact isHomogWeight_zero (d + 1)
  | succ a ih =>
      simp only [powCoeff]
      refine isHomogWeight_finSum (fun j hj => ?_)
      have h1 := isHomogWeight_mul (ih j) (isHomogWeight_uSeries (d - j))
      have heq : j + (d - j) = d := by omega
      rw [heq] at h1
      exact h1

private theorem isHomogWeight_monPullback_uSeries (α β : List Nat) :
    IsHomogWeight (monPullbackCoeff uSeries α β) (listSum β - listSum α) := by
  have haux : ∀ n (α β : List Nat), α.length ≤ n → β.length ≤ n →
      IsHomogWeight (finProd n (fun i =>
        if monExp α i ≤ monExp β i then powCoeff uSeries (monExp α i) (monExp β i - monExp α i) else 0))
        (listSum β - listSum α) := by
    intro n
    induction n with
    | zero =>
        intro α β hα hβ
        have h1 : α = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hα)
        have h2 : β = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hβ)
        subst h1; subst h2
        exact isHomogWeight_uSeries 0
    | succ n ih =>
        intro α β hα hβ
        let a := monExp α 0
        let b := monExp β 0
        let tα := α.tail
        let tβ := β.tail
        have htα : tα.length ≤ n := by show α.tail.length ≤ n; cases α with | nil => exact Nat.zero_le n | cons _ l => simp only [List.tail_cons, List.length_cons] at hα ⊢; omega
        have htβ : tβ.length ≤ n := by show β.tail.length ≤ n; cases β with | nil => exact Nat.zero_le n | cons _ l => simp only [List.tail_cons, List.length_cons] at hβ ⊢; omega
        have hsumα : listSum α = a + listSum tα := by cases α <;> rfl
        have hsumβ : listSum β = b + listSum tβ := by cases β <;> rfl
        rw [finProd_succ_shift]
        have htail : finProd n (fun i =>
            if monExp α (i + 1) ≤ monExp β (i + 1) then
              powCoeff uSeries (monExp α (i + 1)) (monExp β (i + 1) - monExp α (i + 1)) else 0) =
            finProd n (fun i =>
              if monExp tα i ≤ monExp tβ i then
                powCoeff uSeries (monExp tα i) (monExp tβ i - monExp tα i) else 0) := by
          refine finProd_congr (fun i _ => ?_)
          have e1 : monExp α (i + 1) = monExp tα i := by cases α <;> rfl
          have e2 : monExp β (i + 1) = monExp tβ i := by cases β <;> rfl
          rw [e1, e2]
        rw [htail]
        by_cases hle : a ≤ b
        · rw [if_pos hle]
          by_cases hall : ∀ i, monExp tα i ≤ monExp tβ i
          · have hsum_le : listSum tα ≤ listSum tβ := by
              -- Prove directly by induction on tα, tβ
              have : ∀ (u v : List Nat), (∀ i, monExp u i ≤ monExp v i) → listSum u ≤ listSum v := by
                intro u
                induction u with
                | nil => intro v _; exact Nat.zero_le _
                | cons x u ihu =>
                    intro v hv
                    cases v with
                    | nil =>
                        have hx : x ≤ 0 := hv 0
                        have hu : listSum u ≤ 0 := ihu [] (fun i => hv (i + 1))
                        simp only [listSum]; omega
                    | cons y v =>
                        have hx : x ≤ y := hv 0
                        have hu : listSum u ≤ listSum v := ihu v (fun i => hv (i + 1))
                        simp only [listSum]; omega
              exact this tα tβ hall
            have hmul := isHomogWeight_mul (isHomogWeight_powCoeff_uSeries a (b - a)) (ih tα tβ htα htβ)
            have heq : (b - a) + (listSum tβ - listSum tα) = listSum β - listSum α := by
              rw [hsumα, hsumβ]; omega
            rw [heq] at hmul
            exact hmul
          · -- Some coordinate has monExp tα i > monExp tβ i, so tail product is 0!
            have hzero_prod : finProd n (fun i =>
                if monExp tα i ≤ monExp tβ i then
                  powCoeff uSeries (monExp tα i) (monExp tβ i - monExp tα i) else 0) = 0 := by
              -- Constructively find i < n where ¬(monExp tα i ≤ monExp tβ i)
              have hsearch : ∀ m, (∀ i, i < m → monExp tα i ≤ monExp tβ i) ∨
                  ∃ i, i < m ∧ ¬(monExp tα i ≤ monExp tβ i) := by
                intro m
                induction m with
                | zero => exact Or.inl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
                | succ m ihm =>
                    rcases ihm with hgood | ⟨i, hi, hbad⟩
                    · by_cases hcur : monExp tα m ≤ monExp tβ m
                      · exact Or.inl (fun i hi => by
                          by_cases hin : i = m
                          · subst hin; exact hcur
                          · exact hgood i (by omega))
                      · exact Or.inr ⟨m, Nat.lt_succ_self m, hcur⟩
                    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hbad⟩
              rcases hsearch n with hgood | ⟨i0, hi0, hbad⟩
              · exfalso
                apply hall
                intro i
                by_cases hi : i < n
                · exact hgood i hi
                · rw [monExp_of_length_le (by omega)]; exact Nat.zero_le _
              · have hpz : ∀ m (g : Nat → InfPoly), (∃ k, k < m ∧ g k = 0) → finProd m g = 0 := by
                  intro m g
                  induction m with
                  | zero => rintro ⟨k, hk, _⟩; exact False.elim (Nat.not_lt_zero k hk)
                  | succ m ihm =>
                      rintro ⟨k, hk, hgk⟩
                      simp only [finProd]
                      by_cases hkn : k = m
                      · subst hkn; rw [hgk, mul_zero]
                      · rw [ihm ⟨k, by omega, hgk⟩, zero_mul]
                exact hpz n _ ⟨i0, hi0, if_neg hbad⟩
            rw [hzero_prod, mul_zero]
            exact isHomogWeight_zero _
        · rw [if_neg hle, zero_mul]
          exact isHomogWeight_zero _
  unfold monPullbackCoeff
  exact haux (max α.length β.length) α β (Nat.le_max_left _ _) (Nat.le_max_right _ _)

private theorem infCoeff_polyPullback_uSeries_gt (P : RawPoly) (β ω : List Nat)
    (hgt : listSum β < omegaWeight ω) :
    infCoeff (polyPullbackCoeff uSeries P β) ω = 0 := by
  induction P with
  | nil => rfl
  | cons p rest ih =>
      simp only [polyPullbackCoeff, infCoeff_add_op, ih, Int.add_zero]
      have h0 : infCoeff (monPullbackCoeff uSeries p.1 β) ω = 0 :=
        isHomogWeight_monPullback_uSeries p.1 β ω (by omega)
      -- (p.2 : InfPoly) * q has infCoeff = p.2 * infCoeff q
      have hmul_int : ∀ (c : Int) (q : InfPoly) (m : List Nat),
          infCoeff ((c : InfPoly) * q) m = c * infCoeff q m := by
        intro c q m
        have heq : (c : InfPoly) * q = infSmul c q := by
          apply infPoly_ext
          intro k
          rw [infCoeff_mul_op, infCoeff_smul]
          -- Wait: (c : InfPoly) = infMk [([], c)], so infMk [([], c)] * q = infSmul c q!
          have hc : (c : InfPoly) = infMk [([], c)] := by
            apply infPoly_ext
            intro l
            rw [infCoeff_intCast, infCoeff_mk_single]
            change (if trim l = [] then c else 0) = if [] = trim l then c else 0
            by_cases h : trim l = []
            · rw [if_pos h, if_pos h.symm]
            · rw [if_neg h, if_neg (fun h' => h h'.symm)]
          rw [hc]
          refine Quot.inductionOn q (fun Q => ?_)
          change listSumR ((splitPairs k).map (fun x => rawCoeff [([], c)] x.1 * rawCoeff Q x.2)) = c * rawCoeff Q k
          rw [← rawCoeff_polyMul_splitPairs [([], c)] Q k]
          change rawCoeff (Q.map (fun x => (monMul [] x.1, c * x.2)) ++ []) k = c * rawCoeff Q k
          rw [List.append_nil]
          induction Q with
          | nil => simp only [List.map_nil, rawCoeff, Int.mul_zero]
          | cons x xs ihx =>
              change (if trim (monMul [] x.1) = trim k then c * x.2 else 0) +
                  rawCoeff (xs.map (fun x => (monMul [] x.1, c * x.2))) k =
                c * ((if trim x.1 = trim k then x.2 else 0) + rawCoeff xs k)
              rw [monMul_nil_left, trim_idem, ihx, Int.mul_add]
              by_cases h : trim x.1 = trim k
              · rw [if_pos h, if_pos h]
              · rw [if_neg h, if_neg h, Int.mul_zero]
        rw [heq, infCoeff_smul]
      rw [hmul_int, h0, Int.mul_zero]

-- Properties of boundedSeqs
private theorem boundedSeqs_length (k rem : Nat) :
    ∀ l ∈ boundedSeqs k rem, l.length = k := by
  induction k generalizing rem with
  | zero =>
      intro l hl
      simp only [boundedSeqs, List.mem_singleton] at hl
      subst hl; rfl
  | succ k ih =>
      intro l hl
      simp only [boundedSeqs, List.mem_flatMap, List.mem_range, List.mem_map] at hl
      rcases hl with ⟨c, _, l', hl', rfl⟩
      rw [List.length_append, ih _ l' hl', List.length_singleton]

private theorem boundedSeqs_weight (k rem : Nat) :
    ∀ l ∈ boundedSeqs k rem, omegaWeight l ≤ rem := by
  induction k generalizing rem with
  | zero =>
      intro l hl
      simp only [boundedSeqs, List.mem_singleton] at hl
      subst hl; exact Nat.zero_le rem
  | succ k ih =>
      intro l hl
      simp only [boundedSeqs, List.mem_flatMap, List.mem_range, List.mem_map] at hl
      rcases hl with ⟨c, hc, l', hl', rfl⟩
      unfold omegaWeight
      rw [omegaWeightAux_append, boundedSeqs_length k _ l' hl']
      simp only [omegaWeightAux, Nat.add_zero]
      have h1 : omegaWeight l' ≤ rem - c * (k + 1) := ih _ l' hl'
      have h2 : c * (k + 1) ≤ rem := by
        have : c ≤ rem / (k + 1) := by omega
        exact Nat.le_trans (Nat.mul_le_mul_right (k + 1) this) (Nat.div_mul_le_self rem (k + 1))
      unfold omegaWeight at h1
      have h3 : (1 + k) * c = c * (k + 1) := by rw [Nat.mul_comm]; congr 1; omega
      omega

private theorem trim_eq_of_length_eq {l₁ l₂ : List Nat}
    (hlen : l₁.length = l₂.length) (ht : trim l₁ = trim l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons a l₁ ih =>
      cases l₂ with
      | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
      | cons b l₂ =>
          have hab : a = b := (trim_eq_iff _ _).1 ht 0
          have htl : trim l₁ = trim l₂ := (trim_eq_iff _ _).2 (fun i => (trim_eq_iff _ _).1 ht (i + 1))
          simp only [List.length_cons] at hlen
          rw [hab, ih (by omega) htl]

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
      cases h with
      | cons h1 h2 =>
          refine List.Pairwise.cons ?_ (ih h2)
          intro b hb heq
          rcases List.mem_map.1 hb with ⟨a', ha', rfl⟩
          exact h1 a' ha' (hinj a a' heq)

private theorem nodup_append_of {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h2
  | cons a l₁ ih =>
      cases h1 with
      | cons ha hl₁ =>
          refine List.Pairwise.cons ?_ (ih hl₁ (fun x hx => hd x (List.Mem.tail a hx)))
          intro y hy heq
          subst heq
          rcases List.mem_append.1 hy with hy1 | hy2
          · exact ha a hy1 rfl
          · exact hd a (List.Mem.head l₁) hy2

private theorem nodup_flatMap_of {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hd : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ x ∈ f a₁, x ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
      cases hl with
      | cons ha hl' =>
          simp only [List.flatMap_cons]
          refine nodup_append_of (hf a (List.Mem.head l))
            (ih hl' (fun b hb => hf b (List.Mem.tail a hb))
              (fun a₁ h1 a₂ h2 hne => hd a₁ (List.Mem.tail a h1) a₂ (List.Mem.tail a h2) hne))
            (fun x hx hmem => ?_)
          rcases List.mem_flatMap.1 hmem with ⟨b, hb, hxb⟩
          exact hd a (List.Mem.head l) b (List.Mem.tail a hb) (ha b hb) x hx hxb

private theorem boundedSeqs_nodup (k rem : Nat) : (boundedSeqs k rem).Nodup := by
  induction k generalizing rem with
  | zero => exact List.Pairwise.cons (fun _ h => False.elim (List.not_mem_nil h)) List.Pairwise.nil
  | succ k ih =>
      simp only [boundedSeqs]
      refine nodup_flatMap_of List.nodup_range (fun c _ => ?_) (fun c₁ _ c₂ _ hne x hx₁ hx₂ => ?_)
      · exact nodup_map_of_inj (fun _ _ h => List.append_cancel_right h) (ih (rem - c * (k + 1)))
      · rcases List.mem_map.1 hx₁ with ⟨l₁, hl₁, rfl⟩
        rcases List.mem_map.1 hx₂ with ⟨l₂, hl₂, heq⟩
        have hlen : l₁.length = l₂.length := by
          rw [boundedSeqs_length k _ l₁ hl₁, boundedSeqs_length k _ l₂ hl₂]
        have hc : [c₂] = [c₁] := (List.append_inj heq hlen.symm).2
        exact hne (List.cons.inj hc).1.symm

private theorem boundedSeqs_mem_of_length_le (k rem : Nat) :
    ∀ ω : List Nat, ω.length ≤ k → omegaWeight ω ≤ rem →
      ∃ l ∈ boundedSeqs k rem, trim l = trim ω := by
  induction k generalizing rem with
  | zero =>
      intro ω hlen _
      have : ω = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst this
      exact ⟨[], List.Mem.head _, rfl⟩
  | succ k ih =>
      intro ω hlen hw
      let c := monExp ω k
      let ω' : List Nat := List.ofFn (fun i : Fin k => monExp ω i.val)
      have hlen' : ω'.length = k := List.length_ofFn
      have hget' : ∀ i, monExp ω' i = if i < k then monExp ω i else 0 := by
        intro i
        unfold monExp
        rw [List.getD_eq_getElem?_getD]
        by_cases hlt : i < k
        · rw [if_pos hlt]
          have hi : i < ω'.length := by rw [hlen']; exact hlt
          rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]; rfl
        · rw [if_neg hlt, List.getElem?_eq_none (by rw [hlen']; omega), Option.getD_none]
      have heq_trim : trim (ω' ++ [c]) = trim ω := by
        refine (trim_eq_iff _ _).2 (fun i => ?_)
        unfold monExp
        rw [List.getD_eq_getElem?_getD]
        by_cases hlt : i < k
        · have hi : i < ω'.length := by rw [hlen']; exact hlt
          rw [List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
          change monExp ω' i = monExp ω i
          rw [hget' i, if_pos hlt]
        · rw [List.getElem?_append_right (by rw [hlen']; omega), hlen']
          by_cases heq : i = k
          · subst heq; rw [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]; rfl
          · have hgt : 1 ≤ i - k := by omega
            cases hsub : i - k with
            | zero => omega
            | succ d =>
                rw [List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none]
                exact (monExp_of_length_le (by omega)).symm
      have hw_split : omegaWeight ω' + (k + 1) * c = omegaWeight ω := by
        have h1 : omegaWeight (ω' ++ [c]) = omegaWeight ω := by
          rw [← omegaWeight_trim, heq_trim, omegaWeight_trim]
        rw [← h1]
        unfold omegaWeight
        rw [omegaWeightAux_append, hlen']
        simp only [omegaWeightAux, Nat.add_zero]
        have : 1 + k = k + 1 := by omega
        rw [this]
      have hc_lt : c < rem / (k + 1) + 1 := by
        have hmul : (k + 1) * c ≤ rem := by omega
        have hdiv : c ≤ rem / (k + 1) := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ k)).2 (by rw [Nat.mul_comm]; exact hmul)
        omega
      have hw' : omegaWeight ω' ≤ rem - c * (k + 1) := by
        have : (k + 1) * c = c * (k + 1) := Nat.mul_comm _ _
        omega
      rcases ih (rem - c * (k + 1)) ω' (Nat.le_of_eq hlen') hw' with ⟨l', hl', htl'⟩
      refine ⟨l' ++ [c], ?_, ?_⟩
      · simp only [boundedSeqs, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨c, hc_lt, l', hl', rfl⟩
      · have heql : l' = ω' := trim_eq_of_length_eq (by rw [boundedSeqs_length k _ l' hl', hlen']) htl'
        rw [heql]
        exact heq_trim

-- Helper: listSumR over nodup list with unique matching trimmed element
private theorem listSumR_eq_single_mem {R : Type} [CommRing R] {α : Type}
    {l : List α} {a : α} (hl : l.Nodup) (ha : a ∈ l) (g : α → R)
    (h0 : ∀ x ∈ l, x ≠ a → g x = 0) : listSumR (l.map g) = g a := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b l ih =>
      cases hl with
      | cons hb hl' =>
          simp only [List.map_cons, listSumR]
          cases ha with
          | head =>
              have hrest : listSumR (l.map g) = 0 :=
                listSumR_zero l g (fun x hx => h0 x (List.Mem.tail _ hx) (fun h => hb x hx h.symm))
              rw [hrest, add_zero]
          | tail _ ha' =>
              have hne : b ≠ a := hb a ha'
              rw [h0 b (List.Mem.head l) hne, zero_add]
              exact ih hl' ha' (fun x hx hxne => h0 x (List.Mem.tail b hx) hxne)

-- Universal evaluation homomorphism evalPoly f : InfPoly -> R
private def evalRaw {R : Type} [CommRing R] (f : Nat → R) : RawPoly → R
  | [] => 0
  | (ω, c) :: rest => (c : R) * evalMon f ω + evalRaw f rest

private def maxPolyWeight : RawPoly → Nat
  | [] => 0
  | (ω, _) :: rest => max (omegaWeight ω) (maxPolyWeight rest)

private theorem evalRaw_eq_boundedSeqs {R : Type} [CommRing R] (f : Nat → R)
    (P : RawPoly) {N : Nat} (hN : maxPolyWeight P ≤ N) :
    evalRaw f P =
      listSumR ((boundedSeqs N N).map (fun ω => (rawCoeff P ω : R) * evalMon f ω)) := by
  induction P with
  | nil =>
      simp only [evalRaw]
      symm
      exact listSumR_zero _ _ (fun ω _ => by rw [rawCoeff, intCast_zero_eq, zero_mul])
  | cons p rest ih =>
      simp only [maxPolyWeight] at hN
      have hpw : omegaWeight p.1 ≤ N := by omega
      have hrest : maxPolyWeight rest ≤ N := by omega
      simp only [evalRaw]
      rw [ih hrest]
      -- Find unique l0 in boundedSeqs N N with trim l0 = trim p.1
      have hlen_trim : (trim p.1).length ≤ N := by
        have h1 := omegaWeight_ge_length_of_trimmed (trim_idem p.1)
        rw [omegaWeight_trim] at h1
        omega
      rcases boundedSeqs_mem_of_length_le N N (trim p.1) hlen_trim (by rw [omegaWeight_trim]; exact hpw)
        with ⟨l0, hl0, htl0⟩
      rw [trim_idem] at htl0
      have hhead : (p.2 : R) * evalMon f p.1 =
          listSumR ((boundedSeqs N N).map (fun ω =>
            ((if trim p.1 = trim ω then p.2 else 0 : Int) : R) * evalMon f ω)) := by
        symm
        rw [listSumR_eq_single_mem (boundedSeqs_nodup N N) hl0]
        · rw [if_pos htl0.symm, ← evalMon_trim f l0, htl0, evalMon_trim]
        · intro x hx hne
          have htne : trim p.1 ≠ trim x := by
            intro htx
            apply hne
            exact trim_eq_of_length_eq (by rw [boundedSeqs_length N N x hx, boundedSeqs_length N N l0 hl0])
              (htx.symm.trans htl0.symm)
          rw [if_neg htne, intCast_zero_eq, zero_mul]
      rw [hhead, ← listSumR_map_add]
      refine listSumR_congr _ _ _ (fun ω _ => ?_)
      simp only [rawCoeff, intCast_add_eq, add_mul]

private theorem evalRaw_congr {R : Type} [CommRing R] (f : Nat → R) {P Q : RawPoly}
    (h : PolyEq P Q) : evalRaw f P = evalRaw f Q := by
  let N := max (maxPolyWeight P) (maxPolyWeight Q)
  rw [evalRaw_eq_boundedSeqs f P (Nat.le_max_left _ _),
      evalRaw_eq_boundedSeqs f Q (Nat.le_max_right _ _)]
  exact listSumR_congr _ _ _ (fun ω _ => by rw [h ω])

private def evalPoly {R : Type} [CommRing R] (f : Nat → R) : InfPoly → R :=
  Quot.lift (evalRaw f) (fun _ _ h => evalRaw_congr f h)

private theorem evalPoly_eq_boundedSeqs {R : Type} [CommRing R] (f : Nat → R)
    (q : InfPoly) {N : Nat} (hw : ∀ ω, N < omegaWeight ω → infCoeff q ω = 0) :
    evalPoly f q =
      listSumR ((boundedSeqs N N).map (fun ω => (infCoeff q ω : R) * evalMon f ω)) := by
  refine Quot.inductionOn q (fun P hw' => ?_) hw
  let M := max N (maxPolyWeight P)
  have h1 := evalRaw_eq_boundedSeqs f P (Nat.le_max_right N (maxPolyWeight P))
  change evalRaw f P = _
  rw [h1]
  -- Every ω in boundedSeqs M M with omegaWeight ω > N has rawCoeff P ω = 0
  -- And every ω in boundedSeqs N N corresponds bijectively to one in boundedSeqs M M with same trim
  have hbij : listSumR ((boundedSeqs M M).map (fun ω => (rawCoeff P ω : R) * evalMon f ω)) =
      listSumR ((boundedSeqs N N).map (fun ω => (rawCoeff P ω : R) * evalMon f ω)) := by
    -- Express both as evalRaw f of the N-truncated RawPoly!
    let Q : RawPoly := (boundedSeqs N N).map (fun ω => (ω, rawCoeff P ω))
    have hPQ : PolyEq P Q := by
      intro m
      have hQ : rawCoeff Q m =
          listSumR ((boundedSeqs N N).map (fun ω => if trim ω = trim m then rawCoeff P ω else 0)) := by
        -- Prove directly by induction on boundedSeqs N N
        have : ∀ l : List (List Nat),
            rawCoeff (l.map (fun ω => (ω, rawCoeff P ω))) m =
            listSumR (l.map (fun ω => if trim ω = trim m then rawCoeff P ω else 0)) := by
          intro l
          induction l with
          | nil => rfl
          | cons a l ih => simp only [List.map_cons, rawCoeff, listSumR, ih]
        exact this (boundedSeqs N N)
      rw [hQ]
      by_cases hle : omegaWeight m ≤ N
      · have hlen_t : (trim m).length ≤ N := by
          have := omegaWeight_ge_length_of_trimmed (trim_idem m)
          rw [omegaWeight_trim] at this; omega
        rcases boundedSeqs_mem_of_length_le N N (trim m) hlen_t (by rw [omegaWeight_trim]; exact hle)
          with ⟨l0, hl0, htl0⟩
        rw [trim_idem] at htl0
        rw [listSumR_eq_single_mem (boundedSeqs_nodup N N) hl0]
        · rw [if_pos htl0, ← rawCoeff_trim P l0, htl0, rawCoeff_trim]
        · intro x hx hne
          have htne : trim x ≠ trim m := by
            intro htx
            apply hne
            exact trim_eq_of_length_eq (by rw [boundedSeqs_length N N x hx, boundedSeqs_length N N l0 hl0])
              (htx.trans htl0.symm)
          rw [if_neg htne]
      · have h0 : rawCoeff P m = 0 := hw' m (by omega)
        rw [h0]
        symm
        refine listSumR_zero _ _ (fun x hx => ?_)
        have htne : trim x ≠ trim m := by
          intro htx
          have hwx : omegaWeight x ≤ N := boundedSeqs_weight N N x hx
          have : omegaWeight x = omegaWeight m := by rw [← omegaWeight_trim, htx, omegaWeight_trim]
          omega
        rw [if_neg htne]
    rw [← h1, evalRaw_congr f hPQ]
    -- Now compute evalRaw f Q directly!
    have hQeval : ∀ l : List (List Nat),
        evalRaw f (l.map (fun ω => (ω, rawCoeff P ω))) =
        listSumR (l.map (fun ω => (rawCoeff P ω : R) * evalMon f ω)) := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, evalRaw, listSumR, ih]
    exact hQeval (boundedSeqs N N)
  exact hbij

private theorem evalPoly_add {R : Type} [CommRing R] (f : Nat → R) (q₁ q₂ : InfPoly) :
    evalPoly f (q₁ + q₂) = evalPoly f q₁ + evalPoly f q₂ := by
  refine Quot.inductionOn q₁ (fun P₁ => Quot.inductionOn q₂ (fun P₂ => ?_))
  change evalRaw f (polyAdd P₁ P₂) = evalRaw f P₁ + evalRaw f P₂
  induction P₁ with
  | nil => simp only [polyAdd, List.nil_append, evalRaw, zero_add]
  | cons p rest ih =>
      change (p.2 : R) * evalMon f p.1 + evalRaw f (polyAdd rest P₂) =
        ((p.2 : R) * evalMon f p.1 + evalRaw f rest) + evalRaw f P₂
      rw [ih, add_assoc]

private theorem evalPoly_zero {R : Type} [CommRing R] (f : Nat → R) :
    evalPoly f 0 = 0 := rfl

private theorem evalPoly_one {R : Type} [CommRing R] (f : Nat → R) :
    evalPoly f 1 = 1 := by
  change ((1 : Int) : R) * evalMon f [] + 0 = 1
  rw [intCast_one_eq]
  simp only [evalMon, List.length_nil, finProd, mul_one, add_zero]

private theorem evalPoly_intCast {R : Type} [CommRing R] (f : Nat → R) (c : Int) :
    evalPoly f (c : InfPoly) = (c : R) := by
  have hc : (c : InfPoly) = infMk [([], c)] := by
    apply infPoly_ext
    intro m
    rw [infCoeff_intCast, infCoeff_mk_single]
    change (if trim m = [] then c else 0) = if [] = trim m then c else 0
    by_cases h : trim m = []
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  rw [hc]
  change (c : R) * evalMon f [] + 0 = (c : R)
  simp only [evalMon, List.length_nil, finProd, mul_one, add_zero]

private theorem evalPoly_mul {R : Type} [CommRing R] (f : Nat → R) (q₁ q₂ : InfPoly) :
    evalPoly f (q₁ * q₂) = evalPoly f q₁ * evalPoly f q₂ := by
  refine Quot.inductionOn q₁ (fun P₁ => Quot.inductionOn q₂ (fun P₂ => ?_))
  change evalRaw f (polyMul P₁ P₂) = evalRaw f P₁ * evalRaw f P₂
  induction P₁ with
  | nil => simp only [polyMul, List.flatMap_nil, evalRaw, zero_mul]
  | cons p rest ih =>
      change evalRaw f (polyAdd (P₂.map (fun q => (monMul p.1 q.1, p.2 * q.2))) (polyMul rest P₂)) =
        ((p.2 : R) * evalMon f p.1 + evalRaw f rest) * evalRaw f P₂
      have hadd : ∀ A B : RawPoly, evalRaw f (polyAdd A B) = evalRaw f A + evalRaw f B :=
        fun A B => evalPoly_add f (infMk A) (infMk B)
      rw [hadd, ih, add_mul]
      congr 1
      clear ih hadd
      induction P₂ with
      | nil => simp only [List.map_nil, evalRaw, mul_zero]
      | cons q rest₂ ih₂ =>
          simp only [List.map_cons, evalRaw, ih₂, mul_add]
          congr 1
          rw [intCast_mul_eq, evalMon_monMul]
          calc ((p.2 : R) * (q.2 : R)) * (evalMon f p.1 * evalMon f q.1)
              = (p.2 : R) * ((q.2 : R) * (evalMon f p.1 * evalMon f q.1)) := mul_assoc _ _ _
            _ = (p.2 : R) * (evalMon f p.1 * ((q.2 : R) * evalMon f q.1)) := by
                rw [← mul_assoc (q.2 : R), mul_comm (q.2 : R) (evalMon f p.1), mul_assoc (evalMon f p.1)]
            _ = ((p.2 : R) * evalMon f p.1) * ((q.2 : R) * evalMon f q.1) := (mul_assoc _ _ _).symm

private theorem evalPoly_finSum {R : Type} [CommRing R] (f : Nat → R) (n : Nat) (g : Nat → InfPoly) :
    evalPoly f (finSum n g) = finSum n (fun i => evalPoly f (g i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, evalPoly_add, ih]

private theorem evalPoly_finProd {R : Type} [CommRing R] (f : Nat → R) (n : Nat) (g : Nat → InfPoly) :
    evalPoly f (finProd n g) = finProd n (fun i => evalPoly f (g i)) := by
  induction n with
  | zero => exact evalPoly_one f
  | succ n ih => simp only [finProd, evalPoly_mul, ih]

private theorem evalPoly_uSeries {R : Type} [CommRing R] {f : Nat → R} (hf : f 0 = 1) (k : Nat) :
    evalPoly f (uSeries k) = f k := by
  cases k with
  | zero => exact (evalPoly_one f).trans hf.symm
  | succ j =>
      change ((1 : Int) : R) * evalMon f (monVar j) + 0 = f (j + 1)
      rw [intCast_one_eq, one_mul, add_zero]
      unfold evalMon
      change finProd (monPowVar j 1).length (fun j_1 => f (j_1 + 1) ^ monExp (monVar j) j_1) = f (j + 1)
      rw [monPowVar_length j 1 (by omega)]
      rw [finProd_eq_single (Nat.lt_succ_self j)]
      · rw [monExp_monVar, if_pos rfl, pow_succ, pow_zero, one_mul]
      · intro i _ hne
        rw [monExp_monVar, if_neg hne, pow_zero]

private theorem evalPoly_powCoeff {R : Type} [CommRing R] {f : Nat → R} (hf : f 0 = 1)
    (a d : Nat) : evalPoly f (powCoeff uSeries a d) = powCoeff f a d := by
  induction a generalizing d with
  | zero =>
      cases d with
      | zero => exact evalPoly_one f
      | succ d => exact evalPoly_zero f
  | succ a ih =>
      simp only [powCoeff, evalPoly_finSum]
      refine finSum_congr (fun j _ => ?_)
      rw [evalPoly_mul, ih j, evalPoly_uSeries hf]

private theorem evalPoly_monPullback {R : Type} [CommRing R] {f : Nat → R} (hf : f 0 = 1)
    (α β : List Nat) : evalPoly f (monPullbackCoeff uSeries α β) = monPullbackCoeff f α β := by
  unfold monPullbackCoeff
  rw [evalPoly_finProd]
  refine finProd_congr (fun i _ => ?_)
  by_cases h : monExp α i ≤ monExp β i
  · rw [if_pos h, if_pos h, evalPoly_powCoeff hf]
  · rw [if_neg h, if_neg h, evalPoly_zero]

private theorem evalPoly_polyPullback {R : Type} [CommRing R] {f : Nat → R} (hf : f 0 = 1)
    (P : RawPoly) (β : List Nat) :
    evalPoly f (polyPullbackCoeff uSeries P β) = polyPullbackCoeff f P β := by
  induction P with
  | nil => exact evalPoly_zero f
  | cons p rest ih =>
      simp only [polyPullbackCoeff, evalPoly_add, evalPoly_mul, evalPoly_intCast,
                 evalPoly_monPullback hf, ih]

-- ============================================================================
-- Constructive Definition of Landweber-Novikov Operator sOp
-- ============================================================================

private def vecsOfSum : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, W =>
      (List.range (W + 1)).flatMap (fun c =>
        (vecsOfSum n (W - c)).map (fun l => c :: l))

private theorem vecsOfSum_length (n W : Nat) :
    ∀ δ ∈ vecsOfSum n W, δ.length = n := by
  induction n generalizing W with
  | zero =>
      cases W with
      | zero => intro δ h; simp only [vecsOfSum, List.mem_singleton] at h; subst h; rfl
      | succ W => intro δ h; simp only [vecsOfSum] at h; exact False.elim (List.not_mem_nil h)
  | succ n ih =>
      intro δ h
      simp only [vecsOfSum, List.mem_flatMap, List.mem_range, List.mem_map] at h
      rcases h with ⟨c, _, l, hl, rfl⟩
      simp only [List.length_cons, ih _ l hl]

private theorem vecsOfSum_sum (n W : Nat) :
    ∀ δ ∈ vecsOfSum n W, listSum δ = W := by
  induction n generalizing W with
  | zero =>
      cases W with
      | zero => intro δ h; simp only [vecsOfSum, List.mem_singleton] at h; subst h; rfl
      | succ W => intro δ h; simp only [vecsOfSum] at h; exact False.elim (List.not_mem_nil h)
  | succ n ih =>
      intro δ h
      simp only [vecsOfSum, List.mem_flatMap, List.mem_range, List.mem_map] at h
      rcases h with ⟨c, hc, l, hl, rfl⟩
      simp only [listSum, ih _ l hl]
      omega

private theorem vecsOfSum_nodup (n W : Nat) : (vecsOfSum n W).Nodup := by
  induction n generalizing W with
  | zero =>
      cases W with
      | zero => exact List.Pairwise.cons (fun _ h => False.elim (List.not_mem_nil h)) List.Pairwise.nil
      | succ W => exact List.Pairwise.nil
  | succ n ih =>
      simp only [vecsOfSum]
      refine nodup_flatMap_of List.nodup_range (fun c _ => ?_) (fun c₁ _ c₂ _ hne x hx₁ hx₂ => ?_)
      · exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) (ih (W - c))
      · rcases List.mem_map.1 hx₁ with ⟨l₁, _, rfl⟩
        rcases List.mem_map.1 hx₂ with ⟨l₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm

private theorem vecsOfSum_mem (n W : Nat) (δ : List Nat) (hlen : δ.length = n) (hsum : listSum δ = W) :
    δ ∈ vecsOfSum n W := by
  induction n generalizing W δ with
  | zero =>
      have h0 : δ = [] := List.eq_nil_of_length_eq_zero hlen
      subst h0
      simp only [listSum] at hsum
      subst hsum
      exact List.Mem.head _
  | succ n ih =>
      cases δ with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons c l =>
          simp only [List.length_cons] at hlen
          simp only [listSum] at hsum
          simp only [vecsOfSum, List.mem_flatMap, List.mem_range, List.mem_map]
          exact ⟨c, by omega, l, ih (W - c) l (by omega) (by omega), rfl⟩

private def sOpMon (ω α : List Nat) : RawPoly :=
  (vecsOfSum α.length (omegaWeight ω)).map (fun δ =>
    let β := monMul α δ
    (β, infCoeff (monPullbackCoeff uSeries α β) ω))

private def sOp (ω : List Nat) (P : RawPoly) : RawPoly :=
  P.flatMap (fun p => polySmul p.2 (sOpMon ω p.1))

private theorem rawCoeff_sOpMon (ω α β : List Nat) :
    rawCoeff (sOpMon ω α) β = infCoeff (monPullbackCoeff uSeries α β) ω := by
  have hrc : ∀ (l : List (List Nat)),
      rawCoeff (l.map (fun δ => (monMul α δ, infCoeff (monPullbackCoeff uSeries α (monMul α δ)) ω))) β =
      listSumR (l.map (fun δ =>
        if trim (monMul α δ) = trim β then infCoeff (monPullbackCoeff uSeries α (monMul α δ)) ω else 0)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, rawCoeff, listSumR, ih]
  unfold sOpMon
  rw [hrc]
  -- Check if there exists δ ∈ vecsOfSum α.length (omegaWeight ω) with trim (monMul α δ) = trim β
  let δ0 : List Nat := List.ofFn (fun i : Fin α.length => monExp β i.val - monExp α i.val)
  have hδ0_len : δ0.length = α.length := List.length_ofFn
  have hδ0_exp : ∀ i, monExp δ0 i = if i < α.length then monExp β i - monExp α i else 0 := by
    intro i
    change (List.ofFn (fun j : Fin α.length => monExp β j.val - monExp α j.val)).getD i 0 = _
    rw [List.getD_eq_getElem?_getD]
    by_cases hlt : i < α.length
    · rw [if_pos hlt]
      have hi : i < (List.ofFn (fun j : Fin α.length => monExp β j.val - monExp α j.val)).length := by
        rw [List.length_ofFn]; exact hlt
      rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
    · rw [if_neg hlt, List.getElem?_eq_none (by rw [List.length_ofFn]; omega), Option.getD_none]
  by_cases hcond : trim (monMul α δ0) = trim β ∧ listSum δ0 = omegaWeight ω
  · have hmem : δ0 ∈ vecsOfSum α.length (omegaWeight ω) :=
      vecsOfSum_mem α.length (omegaWeight ω) δ0 hδ0_len hcond.2
    rw [listSumR_eq_single_mem (vecsOfSum_nodup α.length (omegaWeight ω)) hmem]
    · rw [if_pos hcond.1]
      have heq_pb : monPullbackCoeff uSeries α (monMul α δ0) = monPullbackCoeff uSeries α β := by
        let N := max (max α.length (monMul α δ0).length) β.length
        rw [monPullbackCoeff_extend uSeries α (monMul α δ0) (n := N) (by omega),
            monPullbackCoeff_extend uSeries α β (n := N) (by omega)]
        refine finProd_congr (fun i _ => ?_)
        have hi : monExp (monMul α δ0) i = monExp β i := (trim_eq_iff _ _).1 hcond.1 i
        rw [hi]
      rw [heq_pb]
    · intro x hx hne
      have htne : trim (monMul α x) ≠ trim β := by
        intro htx
        apply hne
        refine trim_eq_of_length_eq (by rw [vecsOfSum_length _ _ x hx, hδ0_len]) ?_
        refine (trim_eq_iff x δ0).2 (fun i => ?_)
        have h1 := (trim_eq_iff _ _).1 htx i
        have h2 := (trim_eq_iff _ _).1 hcond.1 i
        rw [monExp_monMul] at h1 h2
        omega
      rw [if_neg htne]
  · -- No δ in vecsOfSum matches β, so LHS = 0; show RHS = 0 too!
    have hlhs : listSumR ((vecsOfSum α.length (omegaWeight ω)).map (fun δ =>
        if trim (monMul α δ) = trim β then infCoeff (monPullbackCoeff uSeries α (monMul α δ)) ω else 0)) = 0 := by
      refine listSumR_zero _ _ (fun δ hδ => ?_)
      have htne : trim (monMul α δ) ≠ trim β := by
        intro ht
        apply hcond
        have heqδ : δ = δ0 := by
          refine trim_eq_of_length_eq (by rw [vecsOfSum_length _ _ δ hδ, hδ0_len]) ?_
          refine (trim_eq_iff δ δ0).2 (fun i => ?_)
          rw [hδ0_exp i]
          by_cases hlt : i < α.length
          · rw [if_pos hlt]
            have hi := (trim_eq_iff _ _).1 ht i
            rw [monExp_monMul] at hi
            omega
          · rw [if_neg hlt]
            exact monExp_of_length_le (by rw [vecsOfSum_length _ _ δ hδ]; omega)
        subst heqδ
        exact ⟨ht, vecsOfSum_sum _ _ δ0 hδ⟩
      rw [if_neg htne]
    rw [hlhs]
    symm
    -- Show infCoeff (monPullbackCoeff uSeries α β) ω = 0
    by_cases hle_all : ∀ i, monExp α i ≤ monExp β i ∧ (α.length ≤ i → monExp β i = 0)
    · -- Then trim (monMul α δ0) = trim β, so listSum δ0 ≠ omegaWeight ω!
      have ht0 : trim (monMul α δ0) = trim β := by
        refine (trim_eq_iff _ _).2 (fun i => ?_)
        rw [monExp_monMul, hδ0_exp i]
        by_cases hlt : i < α.length
        · rw [if_pos hlt]; have := (hle_all i).1; omega
        · rw [if_neg hlt, monExp_of_length_le (by omega), (hle_all i).2 (by omega)]
      have hne_sum : listSum δ0 ≠ omegaWeight ω := fun hs => hcond ⟨ht0, hs⟩
      have hsum_eq : listSum α + listSum δ0 = listSum β := by
        rw [← listSum_monMul, ← listSum_trim, ht0, listSum_trim]
      exact isHomogWeight_monPullback_uSeries α β ω (by omega)
    · -- Either some i has monExp β i < monExp α i, OR some i ≥ α.length has monExp β i > 0
      -- In BOTH cases, the i-th factor of monPullbackCoeff uSeries α β is 0!
      have hbad : ∃ i, i < max α.length β.length ∧
          (if monExp α i ≤ monExp β i then powCoeff uSeries (monExp α i) (monExp β i - monExp α i) else 0) = 0 := by
        have hsearch : ∀ n, (∀ i, i < n → monExp α i ≤ monExp β i ∧ (α.length ≤ i → monExp β i = 0)) ∨
            ∃ i, i < n ∧ ¬(monExp α i ≤ monExp β i ∧ (α.length ≤ i → monExp β i = 0)) := by
          intro n
          induction n with
          | zero => exact Or.inl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
          | succ n ihn =>
              rcases ihn with hgood | ⟨i, hi, hb⟩
              · by_cases hcur : monExp α n ≤ monExp β n ∧ (α.length ≤ n → monExp β n = 0)
                · exact Or.inl (fun i hi => by
                    by_cases hin : i = n
                    · subst hin; exact hcur
                    · exact hgood i (by omega))
                · exact Or.inr ⟨n, Nat.lt_succ_self n, hcur⟩
              · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hb⟩
        rcases hsearch (max α.length β.length) with hgood | ⟨i, hi, hb⟩
        · exfalso
          apply hle_all
          intro i
          by_cases hi : i < max α.length β.length
          · exact hgood i hi
          · rw [monExp_of_length_le (by omega), monExp_of_length_le (by omega)]
            exact ⟨Nat.le_refl 0, fun _ => rfl⟩
        · refine ⟨i, hi, ?_⟩
          by_cases h1 : monExp α i ≤ monExp β i
          · rw [if_pos h1]
            have h2 : ¬(α.length ≤ i → monExp β i = 0) := fun h => hb ⟨h1, h⟩
            by_cases hlen : α.length ≤ i
            · have hne0 : monExp β i ≠ 0 := fun h0 => h2 (fun _ => h0)
              rw [monExp_of_length_le hlen, Nat.sub_zero]
              cases hm : monExp β i with
              | zero => exact False.elim (hne0 hm)
              | succ d => rfl
            · exact False.elim (h2 (fun h => False.elim (hlen h)))
          · rw [if_neg h1]
      have hpz : ∀ n (g : Nat → InfPoly), (∃ k, k < n ∧ g k = 0) → finProd n g = 0 := by
        intro n g
        induction n with
        | zero => rintro ⟨k, hk, _⟩; exact False.elim (Nat.not_lt_zero k hk)
        | succ n ihn =>
            rintro ⟨k, hk, hgk⟩
            simp only [finProd]
            by_cases hkn : k = n
            · subst hkn; rw [hgk, mul_zero]
            · rw [ihn ⟨k, by omega, hgk⟩, zero_mul]
      have hpb0 : monPullbackCoeff uSeries α β = 0 := hpz _ _ hbad
      rw [hpb0]
      rfl

private theorem rawCoeff_sOp (ω : List Nat) (P : RawPoly) (β : List Nat) :
    rawCoeff (sOp ω P) β = infCoeff (polyPullbackCoeff uSeries P β) ω := by
  induction P with
  | nil => rfl
  | cons p rest ih =>
      change rawCoeff (polyAdd (polySmul p.2 (sOpMon ω p.1)) (sOp ω rest)) β =
        infCoeff ((p.2 : InfPoly) * monPullbackCoeff uSeries p.1 β + polyPullbackCoeff uSeries rest β) ω
      rw [rawCoeff_polyAdd, rawCoeff_polySmul, rawCoeff_sOpMon, ih, infCoeff_add_op]
      congr 1
      have hmul_int : ∀ (c : Int) (q : InfPoly) (m : List Nat),
          infCoeff ((c : InfPoly) * q) m = c * infCoeff q m := by
        intro c q m
        have hc : (c : InfPoly) = infMk [([], c)] := by
          apply infPoly_ext
          intro l
          rw [infCoeff_intCast, infCoeff_mk_single]
          change (if trim l = [] then c else 0) = if [] = trim l then c else 0
          by_cases h : trim l = []
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (fun h' => h h'.symm)]
        rw [hc]
        refine Quot.inductionOn q (fun Q => ?_)
        change rawCoeff (Q.map (fun x => (monMul [] x.1, c * x.2)) ++ []) m = c * rawCoeff Q m
        rw [List.append_nil]
        induction Q with
        | nil => simp only [List.map_nil, rawCoeff, Int.mul_zero]
        | cons x xs ihx =>
            change (if trim (monMul [] x.1) = trim m then c * x.2 else 0) +
                rawCoeff (xs.map (fun x => (monMul [] x.1, c * x.2))) m =
              c * ((if trim x.1 = trim m then x.2 else 0) + rawCoeff xs m)
            rw [monMul_nil_left, trim_idem, ihx, Int.mul_add]
            by_cases h : trim x.1 = trim m
            · rw [if_pos h, if_pos h]
            · rw [if_neg h, if_neg h, Int.mul_zero]
      exact (hmul_int p.2 _ ω).symm

private def dedupList : List (List Nat) → List (List Nat)
  | [] => []
  | a :: l => if a ∈ l then dedupList l else a :: dedupList l

private theorem mem_dedupList_iff (l : List (List Nat)) (x : List Nat) :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a l ih =>
      simp only [dedupList]
      by_cases ha : a ∈ l
      · rw [if_pos ha, ih]
        constructor
        · intro hx; exact List.Mem.tail a hx
        · intro hx
          cases hx with
          | head => exact ha
          | tail _ hx' => exact hx'
      · rw [if_neg ha]
        constructor
        · intro hx
          cases hx with
          | head => exact List.Mem.head l
          | tail _ hx' => exact List.Mem.tail a (ih.1 hx')
        · intro hx
          cases hx with
          | head => exact List.Mem.head _
          | tail _ hx' => exact List.Mem.tail a (ih.2 hx')

private theorem dedupList_nodup (l : List (List Nat)) : (dedupList l).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
      simp only [dedupList]
      by_cases ha : a ∈ l
      · rw [if_pos ha]; exact ih
      · rw [if_neg ha]
        exact List.Pairwise.cons (fun b hb hba => ha (hba ▸ (mem_dedupList_iff l b).1 hb)) ih

-- Consequence 1: sOp respects trim ω and PolyEq P Q
private theorem sOp_congr {ω₁ ω₂ : List Nat} {P Q : RawPoly}
    (hω : trim ω₁ = trim ω₂) (hP : PolyEq P Q) : PolyEq (sOp ω₁ P) (sOp ω₂ Q) := by
  intro β
  rw [rawCoeff_sOp, rawCoeff_sOp, ← infCoeff_trim _ ω₁, hω, infCoeff_trim]
  -- polyPullbackCoeff uSeries P β = polyPullbackCoeff uSeries Q β since P and Q have same rawCoeff!
  have hpb : polyPullbackCoeff uSeries P β = polyPullbackCoeff uSeries Q β := by
    -- Express polyPullbackCoeff via bounded monomials? Better: both have same evalPoly? No, even simpler:
    -- Show polyPullbackCoeff f P β only depends on PolyEq P Q!
    -- For fixed β, monPullbackCoeff f α β = 0 unless α.length (trimmed) ≤ β.length and listSum α ≤ listSum β!
    have hpb_eq : ∀ (P₁ P₂ : RawPoly), PolyEq P₁ P₂ →
        polyPullbackCoeff uSeries P₁ β = polyPullbackCoeff uSeries P₂ β := by
      intro P₁ P₂ h12
      -- Compare coeff of every ω on both sides, wait: better, prove directly by induction on P₁?
      -- Even simpler: let N = max (listSum β) (max β.length ...)
      -- Any α with monPullbackCoeff uSeries α β ≠ 0 has trim α of length ≤ β.length and sum ≤ listSum β!
      -- Wait: every α in P₁ ++ P₂ has some finite list of trimmed monomials!
      let supp : List (List Nat) := dedupList ((P₁ ++ P₂).map (fun p => trim p.1))
      have hsum : ∀ A : RawPoly, (∀ p ∈ A, trim p.1 ∈ supp) →
          polyPullbackCoeff uSeries A β =
          listSumR (supp.map (fun α => (rawCoeff A α : InfPoly) * monPullbackCoeff uSeries α β)) := by
        intro A hA
        induction A with
        | nil =>
            simp only [polyPullbackCoeff]
            symm
            exact listSumR_zero _ _ (fun α _ => by rw [rawCoeff, intCast_zero_eq, zero_mul])
        | cons p rest ih =>
            simp only [polyPullbackCoeff]
            rw [ih (fun q hq => hA q (List.Mem.tail p hq))]
            have hmem : trim p.1 ∈ supp := hA p (List.Mem.head rest)
            have hnd : supp.Nodup := dedupList_nodup _
            have hhead : (p.2 : InfPoly) * monPullbackCoeff uSeries p.1 β =
                listSumR (supp.map (fun α =>
                  ((if trim p.1 = trim α then p.2 else 0 : Int) : InfPoly) * monPullbackCoeff uSeries α β)) := by
              symm
              rw [listSumR_eq_single_mem hnd hmem]
              · rw [trim_idem, if_pos rfl, monPullbackCoeff_trim_left]
              · intro x hx hne
                have ht : trim x = x := by
                  have hx' : x ∈ (P₁ ++ P₂).map (fun q => trim q.1) := (mem_dedupList_iff _ x).1 hx
                  rcases List.mem_map.1 hx' with ⟨q, _, rfl⟩
                  exact trim_idem q.1
                rw [ht, if_neg (fun h => hne h.symm), intCast_zero_eq, zero_mul]
            rw [hhead, ← listSumR_map_add]
            refine listSumR_congr _ _ _ (fun α _ => ?_)
            simp only [rawCoeff, intCast_add_eq, add_mul]
      rw [hsum P₁ (fun p hp => (mem_dedupList_iff _ _).2 (List.mem_map.2 ⟨p, List.mem_append_left P₂ hp, rfl⟩)),
          hsum P₂ (fun p hp => (mem_dedupList_iff _ _).2 (List.mem_map.2 ⟨p, List.mem_append_right P₁ hp, rfl⟩))]
      exact listSumR_congr _ _ _ (fun α _ => by rw [h12 α])
    exact hpb_eq P Q hP
  rw [hpb]

-- Consequence 2: Z-linearity of sOp
private theorem sOp_add (ω : List Nat) (P Q : RawPoly) :
    PolyEq (sOp ω (polyAdd P Q)) (polyAdd (sOp ω P) (sOp ω Q)) := by
  intro β
  rw [rawCoeff_polyAdd, rawCoeff_sOp, rawCoeff_sOp, rawCoeff_sOp]
  have hpb : polyPullbackCoeff uSeries (polyAdd P Q) β =
      polyPullbackCoeff uSeries P β + polyPullbackCoeff uSeries Q β := by
    induction P with
    | nil => simp only [polyAdd, List.nil_append, polyPullbackCoeff, zero_add]
    | cons p rest ih =>
        change (p.2 : InfPoly) * monPullbackCoeff uSeries p.1 β + polyPullbackCoeff uSeries (polyAdd rest Q) β =
          ((p.2 : InfPoly) * monPullbackCoeff uSeries p.1 β + polyPullbackCoeff uSeries rest β) +
          polyPullbackCoeff uSeries Q β
        rw [ih, add_assoc]
  rw [hpb, infCoeff_add_op]

private theorem sOp_smul (ω : List Nat) (c : Int) (P : RawPoly) :
    PolyEq (sOp ω (polySmul c P)) (polySmul c (sOp ω P)) := by
  intro β
  rw [rawCoeff_polySmul, rawCoeff_sOp, rawCoeff_sOp]
  have hpb : polyPullbackCoeff uSeries (polySmul c P) β =
      (c : InfPoly) * polyPullbackCoeff uSeries P β := by
    induction P with
    | nil => simp only [polySmul, List.map_nil, polyPullbackCoeff, mul_zero]
    | cons p rest ih =>
        change ((c * p.2 : Int) : InfPoly) * monPullbackCoeff uSeries p.1 β +
            polyPullbackCoeff uSeries (polySmul c rest) β =
          (c : InfPoly) * ((p.2 : InfPoly) * monPullbackCoeff uSeries p.1 β + polyPullbackCoeff uSeries rest β)
        rw [ih, intCast_mul_eq, mul_add, mul_assoc]
  rw [hpb]
  have hc : (c : InfPoly) = infMk [([], c)] := by
    apply infPoly_ext
    intro l
    rw [infCoeff_intCast, infCoeff_mk_single]
    change (if trim l = [] then c else 0) = if [] = trim l then c else 0
    by_cases h : trim l = []
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  rw [hc]
  generalize polyPullbackCoeff uSeries P β = q
  refine Quot.inductionOn q (fun Q => ?_)
  change rawCoeff (Q.map (fun x => (monMul [] x.1, c * x.2)) ++ []) ω = c * rawCoeff Q ω
  rw [List.append_nil]
  induction Q with
  | nil => simp only [List.map_nil, rawCoeff, Int.mul_zero]
  | cons x xs ihx =>
      change (if trim (monMul [] x.1) = trim ω then c * x.2 else 0) +
          rawCoeff (xs.map (fun x => (monMul [] x.1, c * x.2))) ω =
        c * ((if trim x.1 = trim ω then x.2 else 0) + rawCoeff xs ω)
      rw [monMul_nil_left, trim_idem, ihx, Int.mul_add]
      by_cases h : trim x.1 = trim ω
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, Int.mul_zero]

-- Consequence 3: Exact Algebro-Geometric Dual Pairing Bridge
private theorem sOp_bridge {R : Type} [CommRing R] {f : Nat → R} (hf : f 0 = 1)
    (P : RawPoly) (β : List Nat) :
    polyPullbackCoeff f P β =
      listSumR ((boundedSeqs (listSum β) (listSum β)).map (fun ω =>
        (rawCoeff (sOp ω P) β : R) * evalMon f ω)) := by
  rw [← evalPoly_polyPullback hf P β]
  rw [evalPoly_eq_boundedSeqs f (polyPullbackCoeff uSeries P β)
    (fun ω hgt => infCoeff_polyPullback_uSeries_gt P β ω hgt)]
  exact listSumR_congr _ _ _ (fun ω _ => by rw [rawCoeff_sOp])

-- Consequence 4: Uniqueness of sOp from the Universal Algebro-Geometric Pullback
private theorem sOp_unique (sOp' : List Nat → RawPoly → RawPoly)
    (hcongr : ∀ ω₁ ω₂ P, trim ω₁ = trim ω₂ → PolyEq (sOp' ω₁ P) (sOp' ω₂ P))
    (hwt : ∀ ω P β, listSum β < omegaWeight ω → rawCoeff (sOp' ω P) β = 0)
    (hbridge : ∀ (R : Type) [CommRing R] (f : Nat → R), f 0 = 1 →
      ∀ P β, polyPullbackCoeff f P β =
        listSumR ((boundedSeqs (listSum β) (listSum β)).map (fun ω =>
          (rawCoeff (sOp' ω P) β : R) * evalMon f ω))) :
    ∀ ω P, PolyEq (sOp' ω P) (sOp ω P) := by
  intro ω P β
  rw [rawCoeff_sOp]
  by_cases hle : omegaWeight ω ≤ listSum β
  · have heq := hbridge InfPoly uSeries uSeries_zero P β
    have hcoeff := congrArg (fun q => infCoeff q ω) heq
    rw [infCoeff_listSumR, List.map_map] at hcoeff
    rw [hcoeff]
    have hlen_t : (trim ω).length ≤ listSum β := by
      have := omegaWeight_ge_length_of_trimmed (trim_idem ω)
      rw [omegaWeight_trim] at this; omega
    rcases boundedSeqs_mem_of_length_le (listSum β) (listSum β) (trim ω) hlen_t
        (by rw [omegaWeight_trim]; exact hle)
      with ⟨l0, hl0, htl0⟩
    rw [trim_idem] at htl0
    have hterm : ∀ x : List Nat,
        infCoeff ((rawCoeff (sOp' x P) β : InfPoly) * evalMon uSeries x) ω =
        if trim x = trim ω then rawCoeff (sOp' x P) β else 0 := by
      intro x
      rw [evalMon_uSeries]
      have hc : (rawCoeff (sOp' x P) β : InfPoly) = infMk [([], rawCoeff (sOp' x P) β)] := by
        apply infPoly_ext
        intro l
        rw [infCoeff_intCast, infCoeff_mk_single]
        change (if trim l = [] then rawCoeff (sOp' x P) β else 0) = if [] = trim l then rawCoeff (sOp' x P) β else 0
        by_cases h : trim l = []
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      rw [hc, infMk_single_mul, Int.mul_one, monMul_nil_left, trim_idem, infCoeff_mk_single, trim_idem]
    simp only [Function.comp_def]
    rw [listSumR_congr _ _ _ (fun x _ => hterm x)]
    rw [listSumR_eq_single_mem (boundedSeqs_nodup _ _) hl0]
    · rw [if_pos htl0]
      exact (hcongr l0 ω P htl0 β).symm
    · intro x hx hne
      have htne : trim x ≠ trim ω := by
        intro htx
        apply hne
        exact trim_eq_of_length_eq (by rw [boundedSeqs_length _ _ x hx, boundedSeqs_length _ _ l0 hl0])
          (htx.trans htl0.symm)
      rw [if_neg htne]
  · rw [hwt ω P β (by omega), infCoeff_polyPullback_uSeries_gt P β ω (by omega)]

-- Consequence 5: Identity s_[] = id and Cartan / Leibniz Formula
private theorem sOp_nil (P : RawPoly) : PolyEq (sOp [] P) P := by
  intro β
  rw [rawCoeff_sOp]
  have h0 : infCoeff (polyPullbackCoeff uSeries P β) [] =
      evalPoly (strictId Int) (polyPullbackCoeff uSeries P β) := by
    rw [evalPoly_eq_boundedSeqs (strictId Int) (polyPullbackCoeff uSeries P β)
      (fun ω hgt => infCoeff_polyPullback_uSeries_gt P β ω hgt)]
    have h0mem : List.replicate (listSum β) 0 ∈ boundedSeqs (listSum β) (listSum β) := by
      have hlen : (List.replicate (listSum β) 0).length = listSum β := List.length_replicate
      have hwt : omegaWeight (List.replicate (listSum β) 0) = 0 := by
        have hrep : ∀ k n, omegaWeightAux k (List.replicate n 0) = 0 := by
          intro k n
          induction n generalizing k with
          | zero => rfl
          | succ n ih => simp only [List.replicate_succ, omegaWeightAux, Nat.mul_zero, Nat.zero_add, ih]
        exact hrep 1 (listSum β)
      rcases boundedSeqs_mem_of_length_le (listSum β) (listSum β) (List.replicate (listSum β) 0)
          (Nat.le_of_eq hlen) (by omega) with ⟨l0, hl0, htl0⟩
      have heq : l0 = List.replicate (listSum β) 0 :=
        trim_eq_of_length_eq (by rw [boundedSeqs_length _ _ l0 hl0, hlen]) htl0
      rw [← heq]; exact hl0
    have htr0 : trim (List.replicate (listSum β) 0) = [] :=
      (trim_eq_nil_iff _).2 (fun i => by
        unfold monExp
        rw [List.getD_eq_getElem?_getD]
        by_cases hlt : i < listSum β
        · have hi : i < (List.replicate (listSum β) 0).length := by rw [List.length_replicate]; exact hlt
          rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_replicate]
        · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega), Option.getD_none])
    symm
    rw [listSumR_eq_single_mem (boundedSeqs_nodup _ _) h0mem]
    · rw [← evalMon_trim, htr0, ← infCoeff_trim _ (List.replicate (listSum β) 0), htr0]
      change infCoeff (polyPullbackCoeff uSeries P β) [] * (1 : Int) = _
      exact Int.mul_one _
    · intro x hx hne
      have htne : trim x ≠ [] := by
        intro ht0
        apply hne
        exact trim_eq_of_length_eq (by rw [boundedSeqs_length _ _ x hx, List.length_replicate])
          (ht0.trans htr0.symm)
      have hev0 : evalMon (strictId Int) x = 0 := by
        rw [← evalMon_trim]
        -- trim x ≠ [], so some j < (trim x).length has monExp (trim x) j > 0
        have hpos : ∃ j, j < (trim x).length ∧ monExp (trim x) j ≠ 0 := by
          have hsearch : ∀ n, (∀ j, j < n → monExp (trim x) j = 0) ∨
              ∃ j, j < n ∧ monExp (trim x) j ≠ 0 := by
            intro n
            induction n with
            | zero => exact Or.inl (fun _ hj => False.elim (Nat.not_lt_zero _ hj))
            | succ n ihn =>
                rcases ihn with h0 | ⟨j, hj, hne'⟩
                · by_cases hcur : monExp (trim x) n = 0
                  · exact Or.inl (fun j hj => by
                      by_cases hjn : j = n
                      · subst hjn; exact hcur
                      · exact h0 j (by omega))
                  · exact Or.inr ⟨n, Nat.lt_succ_self n, hcur⟩
                · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hne'⟩
          rcases hsearch (trim x).length with h0 | hex
          · exfalso
            apply htne
            refine (trim_eq_nil_iff _).2 (fun j => ?_)
            by_cases hj : j < (trim x).length
            · rw [← monExp_trim]; exact h0 j hj
            · rw [← monExp_trim]; exact monExp_of_length_le (by omega)
          · exact hex
        rcases hpos with ⟨j, hj, hne0⟩
        unfold evalMon
        have hpz : ∀ n (g : Nat → Int), (∃ k, k < n ∧ g k = 0) → finProd n g = 0 := by
          intro n g
          induction n with
          | zero => rintro ⟨k, hk, _⟩; exact False.elim (Nat.not_lt_zero k hk)
          | succ n ihn =>
              rintro ⟨k, hk, hgk⟩
              simp only [finProd]
              by_cases hkn : k = n
              · subst hkn; rw [hgk, Int.mul_zero]
              · rw [ihn ⟨k, by omega, hgk⟩, Int.zero_mul]
        refine hpz (trim x).length _ ⟨j, hj, ?_⟩
        cases he : monExp (trim x) j with
        | zero => exact False.elim (hne0 he)
        | succ e =>
            rw [pow_succ]
            change (strictId Int (j + 1)) ^ e * (0 : Int) = 0
            exact Int.mul_zero _
      rw [hev0, Int.mul_zero]
  rw [h0, evalPoly_polyPullback rfl P β, polyPullbackCoeff_strictId]
  rfl

private theorem sOp_cartan (ω : List Nat) (P Q : RawPoly) :
    PolyEq (sOp ω (polyMul P Q))
      ((splitPairs ω).foldr
        (fun p acc => polyAdd (polyMul (sOp p.1 P) (sOp p.2 Q)) acc) polyZero) := by
  intro β
  rw [rawCoeff_sOp, rawCoeff_foldr_add]
  have hpb_mul : polyPullbackCoeff uSeries (polyMul P Q) β =
      listSumR ((splitPairs β).map (fun b =>
        polyPullbackCoeff uSeries P b.1 * polyPullbackCoeff uSeries Q b.2)) := by
    induction P with
    | nil =>
        simp only [polyMul, List.flatMap_nil, polyPullbackCoeff]
        symm
        exact listSumR_zero _ _ (fun b _ => zero_mul _)
    | cons p₁ rest₁ ih₁ =>
        have hadd : ∀ A B : RawPoly,
            polyPullbackCoeff uSeries (polyAdd A B) β =
            polyPullbackCoeff uSeries A β + polyPullbackCoeff uSeries B β := by
          intro A B
          induction A with
          | nil => simp only [polyAdd, List.nil_append, polyPullbackCoeff, zero_add]
          | cons a rest ih =>
              change (a.2 : InfPoly) * monPullbackCoeff uSeries a.1 β + polyPullbackCoeff uSeries (polyAdd rest B) β =
                ((a.2 : InfPoly) * monPullbackCoeff uSeries a.1 β + polyPullbackCoeff uSeries rest β) +
                polyPullbackCoeff uSeries B β
              rw [ih, add_assoc]
        change polyPullbackCoeff uSeries (polyAdd (Q.map (fun q => (monMul p₁.1 q.1, p₁.2 * q.2))) (polyMul rest₁ Q)) β = _
        rw [hadd, ih₁]
        have hhead : polyPullbackCoeff uSeries (Q.map (fun q => (monMul p₁.1 q.1, p₁.2 * q.2))) β =
            listSumR ((splitPairs β).map (fun b =>
              ((p₁.2 : InfPoly) * monPullbackCoeff uSeries p₁.1 b.1) * polyPullbackCoeff uSeries Q b.2)) := by
          clear ih₁ hadd
          induction Q with
          | nil =>
              simp only [List.map_nil, polyPullbackCoeff]
              symm
              exact listSumR_zero _ _ (fun b _ => mul_zero _)
          | cons q₁ rest₂ ih₂ =>
              simp only [List.map_cons, polyPullbackCoeff]
              rw [ih₂, intCast_mul_eq, monPullbackCoeff_monMul, listSumR_mul_left, List.map_map, ← listSumR_map_add]
              refine listSumR_congr _ _ _ (fun b _ => ?_)
              rw [mul_add]
              congr 1
              calc ((p₁.2 : InfPoly) * (q₁.2 : InfPoly)) *
                    (monPullbackCoeff uSeries p₁.1 b.1 * monPullbackCoeff uSeries q₁.1 b.2)
                  = (p₁.2 : InfPoly) * ((q₁.2 : InfPoly) *
                    (monPullbackCoeff uSeries p₁.1 b.1 * monPullbackCoeff uSeries q₁.1 b.2)) := mul_assoc _ _ _
                _ = (p₁.2 : InfPoly) * (monPullbackCoeff uSeries p₁.1 b.1 *
                    ((q₁.2 : InfPoly) * monPullbackCoeff uSeries q₁.1 b.2)) := by
                    rw [← mul_assoc (q₁.2 : InfPoly), mul_comm (q₁.2 : InfPoly) (monPullbackCoeff uSeries p₁.1 b.1),
                        mul_assoc (monPullbackCoeff uSeries p₁.1 b.1)]
                _ = ((p₁.2 : InfPoly) * monPullbackCoeff uSeries p₁.1 b.1) *
                    ((q₁.2 : InfPoly) * monPullbackCoeff uSeries q₁.1 b.2) := (mul_assoc _ _ _).symm
        rw [hhead, ← listSumR_map_add]
        refine listSumR_congr _ _ _ (fun b _ => ?_)
        simp only [polyPullbackCoeff, add_mul]
  rw [hpb_mul, infCoeff_listSumR, List.map_map]
  simp only [Function.comp_def]
  rw [listSumR_congr _ _ _ (fun b _ => infCoeff_mul_op _ _ ω)]
  -- Swap the two listSumR sums: over b ∈ splitPairs β and w ∈ splitPairs ω
  have hswap : ∀ {α₁ α₂ : Type} (l₁ : List α₁) (l₂ : List α₂) (F : α₁ → α₂ → Int),
      listSumR (l₁.map (fun a => listSumR (l₂.map (fun b => F a b)))) =
      listSumR (l₂.map (fun b => listSumR (l₁.map (fun a => F a b)))) := by
    intro α₁ α₂ l₁ l₂ F
    induction l₁ with
    | nil =>
        simp only [List.map_nil, listSumR]
        symm
        exact listSumR_zero _ _ (fun _ _ => rfl)
    | cons a l₁ ih =>
        simp only [List.map_cons, listSumR, ih, ← listSumR_map_add]
  rw [hswap]
  refine listSumR_congr _ _ _ (fun w _ => ?_)
  rw [rawCoeff_polyMul_splitPairs]
  exact listSumR_congr _ _ _ (fun b _ => by rw [rawCoeff_sOp, rawCoeff_sOp])


-- ============================================================================
-- Section 4c: Single-Variable Action, Witt Differential Operators, Quadratic
-- Relations, Witt Lie Bracket, Non-Degeneracy Witness, and Faithfulness
-- ============================================================================

private theorem replicate_succ_eq_append (n x : Nat) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change x :: List.replicate (n + 1) x = x :: (List.replicate n x ++ [x])
      rw [ih]

private theorem listSum_monVar (i : Nat) : listSum (monVar i) = 1 :=
  listSum_monPowVar i 1

private theorem finProd_add {R : Type} [CommRing R] (n m : Nat) (g : Nat → R) :
    finProd (n + m) g = finProd n g * finProd m (fun i => g (n + i)) := by
  induction m with
  | zero => simp only [Nat.add_zero, finProd, mul_one]
  | succ m ih =>
      rw [← Nat.add_assoc, finProd, ih, finProd, mul_assoc]

private theorem monPullbackCoeff_trim_right {R : Type} [CommRing R] (f : Nat → R) (α β : List Nat) :
    monPullbackCoeff f α (trim β) = monPullbackCoeff f α β := by
  let N := max α.length β.length
  rw [monPullbackCoeff_extend f α (trim β) (n := N) (by
        have := trim_length_le β; omega),
      monPullbackCoeff_extend f α β (n := N) (by omega)]
  refine finProd_congr (fun i _ => ?_)
  rw [monExp_trim]

private theorem polyEq_refl (P : RawPoly) : PolyEq P P := fun _ => rfl

private theorem polyEq_symm {P Q : RawPoly} (h : PolyEq P Q) : PolyEq Q P :=
  fun m => (h m).symm

private theorem polyEq_trans {P Q R : RawPoly} (h₁ : PolyEq P Q) (h₂ : PolyEq Q R) : PolyEq P R :=
  fun m => (h₁ m).trans (h₂ m)

private theorem polyAdd_congr {P₁ P₂ Q₁ Q₂ : RawPoly} (h₁ : PolyEq P₁ P₂) (h₂ : PolyEq Q₁ Q₂) :
    PolyEq (polyAdd P₁ Q₁) (polyAdd P₂ Q₂) := by
  intro m; rw [rawCoeff_polyAdd, rawCoeff_polyAdd, h₁ m, h₂ m]

private theorem polySmul_congr (c : Int) {P Q : RawPoly} (h : PolyEq P Q) :
    PolyEq (polySmul c P) (polySmul c Q) := by
  intro m; rw [rawCoeff_polySmul, rawCoeff_polySmul, h m]

private theorem polyMul_congr {P₁ P₂ Q₁ Q₂ : RawPoly} (h₁ : PolyEq P₁ P₂) (h₂ : PolyEq Q₁ Q₂) :
    PolyEq (polyMul P₁ Q₁) (polyMul P₂ Q₂) := by
  intro m
  rw [rawCoeff_polyMul_splitPairs, rawCoeff_polyMul_splitPairs]
  exact listSumR_congr _ _ _ (fun p _ => by rw [h₁ p.1, h₂ p.2])

private theorem rawCoeff_polyMul_single_left (α : List Nat) (c : Int) (P : RawPoly) (β : List Nat) :
    rawCoeff (polyMul [(α, c)] P) β =
      rawCoeff (P.map (fun p => (monMul α p.1, c * p.2))) β := by
  change rawCoeff (P.map (fun p => (monMul α p.1, c * p.2)) ++ []) β = _
  rw [List.append_nil]

private theorem polyPullbackCoeff_polyVar_any (i : Nat) (β : List Nat) :
    polyPullbackCoeff uSeries (polyVar i) β =
      if trim β = monPowVar i (monExp β i) ∧ 1 ≤ monExp β i
      then uSeries (monExp β i - 1)
      else 0 := by
  have h1 : polyPullbackCoeff uSeries (polyVar i) β = monPullbackCoeff uSeries (monVar i) β := by
    change ((1 : Int) : InfPoly) * monPullbackCoeff uSeries (monVar i) β + 0 = _
    rw [intCast_one_eq, one_mul, add_zero]
  rw [h1]
  by_cases hcond : trim β = monPowVar i (monExp β i) ∧ 1 ≤ monExp β i
  · rw [if_pos hcond, ← monPullbackCoeff_trim_right, hcond.1]
    cases hm : monExp β i with
    | zero => have := hcond.2; omega
    | succ k =>
        have hpv := polyPullbackCoeff_polyVar uSeries i k
        have h1' : polyPullbackCoeff uSeries (polyVar i) (monPowVar i (k + 1)) =
            monPullbackCoeff uSeries (monVar i) (monPowVar i (k + 1)) := by
          change ((1 : Int) : InfPoly) * monPullbackCoeff uSeries (monVar i) (monPowVar i (k + 1)) + 0 = _
          rw [intCast_one_eq, one_mul, add_zero]
        rw [← h1', hpv]
        rfl
  · rw [if_neg hcond]
    have hpz : ∀ n (g : Nat → InfPoly), (∃ k, k < n ∧ g k = 0) → finProd n g = 0 := by
      intro n g
      induction n with
      | zero => rintro ⟨k, hk, _⟩; exact False.elim (Nat.not_lt_zero k hk)
      | succ n ihn =>
          rintro ⟨k, hk, hgk⟩
          simp only [finProd]
          by_cases hkn : k = n
          · subst hkn; rw [hgk, mul_zero]
          · rw [ihn ⟨k, by omega, hgk⟩, zero_mul]
    unfold monPullbackCoeff
    by_cases hi0 : monExp β i = 0
    · refine hpz _ _ ⟨i, ?_, ?_⟩
      · have hlen : (monVar i).length = i + 1 := monPowVar_length i 1 (by omega)
        omega
      · rw [monExp_monVar, if_pos rfl, hi0, if_neg (by omega)]
    · have hsearch : ∀ n, (∀ j, j < n → j ≠ i → monExp β j = 0) ∨
          ∃ j, j < n ∧ j ≠ i ∧ monExp β j ≠ 0 := by
        intro n
        induction n with
        | zero => exact Or.inl (fun _ hj _ => False.elim (Nat.not_lt_zero _ hj))
        | succ n ihn =>
            rcases ihn with h0 | ⟨j, hj, hji, hne⟩
            · by_cases hcur : n ≠ i → monExp β n = 0
              · exact Or.inl (fun j hj hji => by
                  by_cases hjn : j = n
                  · subst hjn; exact hcur hji
                  · exact h0 j (by omega) hji)
              · by_cases hni : n = i
                · exact False.elim (hcur (fun h => False.elim (h hni)))
                · have hne' : monExp β n ≠ 0 := fun h0' => hcur (fun _ => h0')
                  exact Or.inr ⟨n, Nat.lt_succ_self n, hni, hne'⟩
            · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hji, hne⟩
      rcases hsearch β.length with h0 | ⟨j, hj, hji, hne⟩
      · exfalso
        apply hcond
        refine ⟨?_, by omega⟩
        rw [← trim_monPowVar i (monExp β i)]
        refine (trim_eq_iff β (monPowVar i (monExp β i))).2 (fun j => ?_)
        rw [monExp_monPowVar]
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl]
        · rw [if_neg hji]
          by_cases hjlt : j < β.length
          · exact h0 j hjlt hji
          · exact monExp_of_length_le (by omega)
      · refine hpz _ _ ⟨j, by omega, ?_⟩
        rw [monExp_monVar, if_neg hji, if_pos (Nat.zero_le _), Nat.sub_zero]
        cases hbj : monExp β j with
        | zero => exact False.elim (hne hbj)
        | succ d => rfl

-- Action of sOp on single variables x_i
private theorem sOp_monVar_polyVar (i k : Nat) (hk : 1 ≤ k) :
    PolyEq (sOp (monVar (k - 1)) (polyVar i)) [(monPowVar i (k + 1), 1)] := by
  intro β
  rw [rawCoeff_sOp, polyPullbackCoeff_polyVar_any, rawCoeff_single, trim_monPowVar]
  by_cases hcond : trim β = monPowVar i (monExp β i) ∧ 1 ≤ monExp β i
  · rw [if_pos hcond, hcond.1]
    cases hm : monExp β i - 1 with
    | zero =>
        have hbi : monExp β i = 1 := by omega
        rw [hbi]
        have hne1 : trim (monVar (k - 1)) ≠ [] := by
          rw [trim_monVar]
          intro h0
          have := congrArg listSum h0
          rw [listSum_monVar] at this
          simp only [listSum] at this
          omega
        have hne2 : monPowVar i (k + 1) ≠ monPowVar i 1 := by
          intro h0
          have := congrArg (fun l => monExp l i) h0
          rw [monExp_monPowVar, monExp_monPowVar, if_pos rfl, if_pos rfl] at this
          omega
        rw [uSeries_zero, infCoeff_one, if_neg hne1, if_neg hne2]
    | succ m =>
        have hbi : monExp β i = m + 2 := by omega
        rw [hbi]
        change infCoeff (infMk [(monVar m, 1)]) (monVar (k - 1)) = _
        rw [infCoeff_mk_single, trim_monVar, trim_monVar]
        by_cases hmk : m = k - 1
        · subst hmk
          have hk2 : k - 1 + 2 = k + 1 := by omega
          rw [if_pos rfl, hk2, if_pos rfl]
        · have hne1 : monVar m ≠ monVar (k - 1) := by
            intro h0
            have := congrArg (fun l => monExp l m) h0
            rw [monExp_monVar, monExp_monVar, if_pos rfl, if_neg (fun h => hmk h)] at this
            omega
          have hne2 : monPowVar i (k + 1) ≠ monPowVar i (m + 2) := by
            intro h0
            have := congrArg (fun l => monExp l i) h0
            rw [monExp_monPowVar, monExp_monPowVar, if_pos rfl, if_pos rfl] at this
            omega
          rw [if_neg hne1, if_neg hne2]
  · rw [if_neg hcond, infCoeff_zero]
    have hne : monPowVar i (k + 1) ≠ trim β := by
      intro h0
      apply hcond
      have hbi : monExp β i = k + 1 := by
        rw [← monExp_trim, ← h0, monExp_monPowVar, if_pos rfl]
      exact ⟨by rw [hbi]; exact h0.symm, by omega⟩
    rw [if_neg hne]

private theorem sOp_ge_two_polyVar (i : Nat) (ω : List Nat) (hω : 2 ≤ listSum ω) :
    PolyEq (sOp ω (polyVar i)) polyZero := by
  intro β
  rw [rawCoeff_sOp, polyPullbackCoeff_polyVar_any]
  change _ = 0
  by_cases hcond : trim β = monPowVar i (monExp β i) ∧ 1 ≤ monExp β i
  · rw [if_pos hcond]
    cases hm : monExp β i - 1 with
    | zero =>
        rw [uSeries_zero, infCoeff_one]
        have hne : trim ω ≠ [] := by
          intro h0
          have := congrArg listSum h0
          rw [listSum_trim] at this
          simp only [listSum] at this
          omega
        rw [if_neg hne]
    | succ m =>
        change infCoeff (infMk [(monVar m, 1)]) ω = 0
        rw [infCoeff_mk_single, trim_monVar]
        have hne : monVar m ≠ trim ω := by
          intro h0
          have := congrArg listSum h0
          rw [listSum_trim, listSum_monVar] at this
          omega
        rw [if_neg hne]
  · rw [if_neg hcond, infCoeff_zero]

-- splitPairs helpers for monVar, monPowVar _ 2, and monMul (monVar j) (monVar k)
private theorem splitPairs_replicate_zero (n : Nat) (l : List Nat) :
    splitPairs (List.replicate n 0 ++ l) =
      (splitPairs l).map (fun p => (List.replicate n 0 ++ p.1, List.replicate n 0 ++ p.2)) := by
  induction n with
  | zero =>
      simp only [List.replicate_zero, List.nil_append]
      symm
      exact List.map_id _
  | succ n ih =>
      simp only [List.replicate_succ, List.cons_append, splitPairs]
      have hr : List.range 1 = [0] := rfl
      rw [hr, List.flatMap_cons, List.flatMap_nil, List.append_nil, ih, List.map_map]
      rfl

private theorem trim_replicate_zero (n : Nat) : trim (List.replicate n 0) = [] := by
  refine (trim_eq_nil_iff _).2 (fun i => ?_)
  unfold monExp
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : i < n
  · have hi : i < (List.replicate n 0).length := by rw [List.length_replicate]; exact hlt
    rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_replicate]
  · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega), Option.getD_none]

private theorem sOp_leibniz (j : Nat) (P Q : RawPoly) :
    PolyEq (sOp (monVar j) (polyMul P Q))
      (polyAdd (polyMul P (sOp (monVar j) Q)) (polyMul (sOp (monVar j) P) Q)) := by
  have hsp : splitPairs (monVar j) =
      [(List.replicate j 0 ++ [0], monVar j), (monVar j, List.replicate j 0 ++ [0])] := by
    unfold monVar monPowVar
    rw [if_neg (by omega), splitPairs_replicate_zero]
    rfl
  intro β
  rw [sOp_cartan (monVar j) P Q β, hsp]
  simp only [List.foldr_cons, List.foldr_nil, rawCoeff_polyAdd]
  have hzero : rawCoeff polyZero β = 0 := rfl
  rw [hzero, Int.add_zero]
  have htr : trim (List.replicate j 0 ++ [0]) = trim [] := by
    rw [← replicate_succ_eq_append, trim_replicate_zero]; rfl
  have hP0 : PolyEq (sOp (List.replicate j 0 ++ [0]) P) P :=
    polyEq_trans (sOp_congr htr (polyEq_refl P)) (sOp_nil P)
  have hQ0 : PolyEq (sOp (List.replicate j 0 ++ [0]) Q) Q :=
    polyEq_trans (sOp_congr htr (polyEq_refl Q)) (sOp_nil Q)
  rw [polyMul_congr hP0 (polyEq_refl _) β, polyMul_congr (polyEq_refl _) hQ0 β]

private theorem sOp_monVar_const (j : Nat) :
    PolyEq (sOp (monVar j) [([], 1)]) polyZero := by
  intro β
  rw [rawCoeff_sOp]
  change infCoeff (((1 : Int) : InfPoly) * monPullbackCoeff uSeries [] β + 0) (monVar j) = 0
  rw [intCast_one_eq, one_mul, add_zero]
  by_cases hβ : trim β = []
  · rw [← monPullbackCoeff_trim_right, hβ]
    change infCoeff (1 : InfPoly) (monVar j) = 0
    rw [infCoeff_one, trim_monVar]
    have hne : monVar j ≠ [] := by
      intro h0
      have := congrArg listSum h0
      rw [listSum_monVar] at this
      simp only [listSum] at this
      omega
    rw [if_neg hne]
  · have hpos : ∃ i, i < β.length ∧ monExp β i ≠ 0 := by
      have hsearch : ∀ n, (∀ i, i < n → monExp β i = 0) ∨ ∃ i, i < n ∧ monExp β i ≠ 0 := by
        intro n
        induction n with
        | zero => exact Or.inl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
        | succ n ihn =>
            rcases ihn with h0 | ⟨i, hi, hne⟩
            · by_cases hc : monExp β n = 0
              · exact Or.inl (fun i hi => by
                  by_cases hin : i = n
                  · subst hin; exact hc
                  · exact h0 i (by omega))
              · exact Or.inr ⟨n, Nat.lt_succ_self n, hc⟩
            · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hne⟩
      rcases hsearch β.length with h0 | hex
      · exfalso; apply hβ
        refine (trim_eq_nil_iff β).2 (fun i => ?_)
        by_cases hi : i < β.length
        · exact h0 i hi
        · exact monExp_of_length_le (by omega)
      · exact hex
    rcases hpos with ⟨i, hi, hne⟩
    have hpz : ∀ n (g : Nat → InfPoly), (∃ k, k < n ∧ g k = 0) → finProd n g = 0 := by
      intro n g
      induction n with
      | zero => rintro ⟨k, hk, _⟩; exact False.elim (Nat.not_lt_zero k hk)
      | succ n ihn =>
          rintro ⟨k, hk, hgk⟩
          simp only [finProd]
          by_cases hkn : k = n
          · subst hkn; rw [hgk, mul_zero]
          · rw [ihn ⟨k, by omega, hgk⟩, zero_mul]
    have hpb0 : monPullbackCoeff uSeries [] β = 0 := by
      unfold monPullbackCoeff
      refine hpz _ _ ⟨i, by simp only [List.length_nil]; omega, ?_⟩
      change (if 0 ≤ monExp β i then powCoeff uSeries 0 (monExp β i - 0) else 0) = 0
      rw [if_pos (Nat.zero_le _), Nat.sub_zero]
      cases hbi : monExp β i with
      | zero => exact False.elim (hne hbi)
      | succ d => rfl
    rw [hpb0, infCoeff_zero]

-- Witt differential operator D_k = sum_i x_i^{k+1} d/dx_i
private theorem listSumR_range_eq_finSum {R : Type} [CommRing R] (n : Nat) (g : Nat → R) :
    listSumR ((List.range n).map g) = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      have happ : ∀ (l₁ l₂ : List R), listSumR (l₁ ++ l₂) = listSumR l₁ + listSumR l₂ := by
        intro l₁ l₂
        induction l₁ with
        | nil => simp only [List.nil_append, listSumR, zero_add]
        | cons a l ih1 => simp only [List.cons_append, listSumR, ih1, add_assoc]
      rw [happ, ih, listSumR, listSumR, add_zero, finSum]

private theorem rawCoeff_wittDiff_single (k : Nat) (α : List Nat) (c : Int) (β : List Nat) :
    rawCoeff (wittDiff k [(α, c)]) β =
      finSum α.length (fun i =>
        if trim (monMul α (monPowVar i k)) = trim β then c * (monExp α i : Int) else 0) := by
  unfold wittDiff
  have hmax : polyMaxVar [(α, c)] = α.length := by
    simp only [polyMaxVar, Nat.max_zero]
  rw [hmax, rawCoeff_foldr_add, listSumR_range_eq_finSum]
  refine finSum_congr (fun i _ => ?_)
  unfold polyPartial
  rw [rawCoeff_polyMul_single_left]
  simp only [List.map_cons, List.map_nil, rawCoeff_single, Int.one_mul]
  by_cases ha : monExp α i = 0
  · rw [ha, Int.ofNat_zero, Int.mul_zero]
    split <;> split <;> rfl
  · have htr : trim (monMul (monPowVar i (k + 1)) (monDec α i)) = trim (monMul α (monPowVar i k)) := by
      refine (trim_eq_iff _ _).2 (fun j => ?_)
      rw [monExp_monMul, monExp_monMul, monExp_monPowVar, monExp_monPowVar, monExp_monDec]
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl, if_pos rfl, if_pos rfl]; omega
      · rw [if_neg hji, if_neg hji, if_neg hji]; omega
    rw [htr]

private theorem rawCoeff_wittDiff_extend (k : Nat) (P : RawPoly) (N : Nat) (hN : polyMaxVar P ≤ N) (β : List Nat) :
    rawCoeff (wittDiff k P) β =
      finSum N (fun i => rawCoeff (polyMul [(monPowVar i (k + 1), 1)] (polyPartial i P)) β) := by
  unfold wittDiff
  rw [rawCoeff_foldr_add, listSumR_range_eq_finSum]
  have hzero_ge : ∀ (Q : RawPoly) (i : Nat), polyMaxVar Q ≤ i →
      rawCoeff (polyMul [(monPowVar i (k + 1), 1)] (polyPartial i Q)) β = 0 := by
    intro Q i
    induction Q with
    | nil => intro _; rfl
    | cons p rest ih =>
        intro hi
        simp only [polyMaxVar] at hi
        rw [rawCoeff_polyMul_single_left]
        change (if trim (monMul (monPowVar i (k + 1)) (monDec p.1 i)) = trim β then 1 * (p.2 * (monExp p.1 i : Int)) else 0) +
          rawCoeff ((polyPartial i rest).map (fun q => (monMul (monPowVar i (k + 1)) q.1, 1 * q.2))) β = 0
        have he0 : monExp p.1 i = 0 := monExp_of_length_le (by omega)
        rw [he0, Int.ofNat_zero, Int.mul_zero, Int.mul_zero]
        have hite : (if trim (monMul (monPowVar i (k + 1)) (monDec p.1 i)) = trim β then (0 : Int) else 0) = 0 := by
          split <;> rfl
        rw [hite, Int.zero_add, ← rawCoeff_polyMul_single_left]
        exact ih (by omega)
  have hdiff : ∀ d, finSum (polyMaxVar P + d) (fun i =>
      rawCoeff (polyMul [(monPowVar i (k + 1), 1)] (polyPartial i P)) β) =
      finSum (polyMaxVar P) (fun i =>
        rawCoeff (polyMul [(monPowVar i (k + 1), 1)] (polyPartial i P)) β) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ihd =>
        rw [← Nat.add_assoc, finSum, hzero_ge P (polyMaxVar P + d) (by omega), add_zero, ihd]
  have hNeq : N = polyMaxVar P + (N - polyMaxVar P) := by omega
  rw [hNeq, hdiff (N - polyMaxVar P)]

private theorem wittDiff_add (k : Nat) (P Q : RawPoly) :
    PolyEq (wittDiff k (polyAdd P Q)) (polyAdd (wittDiff k P) (wittDiff k Q)) := by
  intro β
  let N := max (polyMaxVar (polyAdd P Q)) (max (polyMaxVar P) (polyMaxVar Q))
  rw [rawCoeff_polyAdd,
      rawCoeff_wittDiff_extend k (polyAdd P Q) N (by omega) β,
      rawCoeff_wittDiff_extend k P N (by omega) β,
      rawCoeff_wittDiff_extend k Q N (by omega) β,
      ← finSum_add]
  refine finSum_congr (fun i _ => ?_)
  rw [rawCoeff_polyMul_single_left, rawCoeff_polyMul_single_left, rawCoeff_polyMul_single_left]
  unfold polyPartial polyAdd
  rw [List.map_append, List.map_append]
  exact rawCoeff_polyAdd _ _ β

private theorem wittDiff_smul (k : Nat) (c : Int) (P : RawPoly) :
    PolyEq (wittDiff k (polySmul c P)) (polySmul c (wittDiff k P)) := by
  intro β
  let N := max (polyMaxVar (polySmul c P)) (polyMaxVar P)
  rw [rawCoeff_polySmul,
      rawCoeff_wittDiff_extend k (polySmul c P) N (by omega) β,
      rawCoeff_wittDiff_extend k P N (by omega) β,
      finSum_mul_left]
  refine finSum_congr (fun i _ => ?_)
  have hstep : ∀ (Q : RawPoly),
      rawCoeff (polyMul [(monPowVar i (k + 1), 1)] (polyPartial i (polySmul c Q))) β =
        c * rawCoeff (polyMul [(monPowVar i (k + 1), 1)] (polyPartial i Q)) β := by
    intro Q
    induction Q with
    | nil =>
        change rawCoeff [] β = c * rawCoeff [] β
        simp only [rawCoeff, Int.mul_zero]
    | cons p rest ih =>
        rw [rawCoeff_polyMul_single_left, rawCoeff_polyMul_single_left]
        change (if trim (monMul (monPowVar i (k + 1)) (monDec p.1 i)) = trim β then 1 * (c * p.2 * (monExp p.1 i : Int)) else 0) +
          rawCoeff ((polyPartial i (polySmul c rest)).map (fun q => (monMul (monPowVar i (k + 1)) q.1, 1 * q.2))) β =
          c * ((if trim (monMul (monPowVar i (k + 1)) (monDec p.1 i)) = trim β then 1 * (p.2 * (monExp p.1 i : Int)) else 0) +
          rawCoeff ((polyPartial i rest).map (fun q => (monMul (monPowVar i (k + 1)) q.1, 1 * q.2))) β)
        rw [← rawCoeff_polyMul_single_left, ← rawCoeff_polyMul_single_left, ih, Int.mul_add]
        congr 1
        by_cases h : trim (monMul (monPowVar i (k + 1)) (monDec p.1 i)) = trim β
        · rw [if_pos h, if_pos h, Int.one_mul, Int.one_mul, Int.mul_assoc]
        · rw [if_neg h, if_neg h, Int.mul_zero]
  exact hstep P

private theorem wittDiff_monMul_single (k : Nat) (α₁ α₂ : List Nat) :
    PolyEq (wittDiff k [(monMul α₁ α₂, 1)])
      (polyAdd (polyMul [(α₁, 1)] (wittDiff k [(α₂, 1)]))
        (polyMul (wittDiff k [(α₁, 1)]) [(α₂, 1)])) := by
  intro β
  let N := max (monMul α₁ α₂).length (max α₁.length α₂.length)
  have hsingle_ext : ∀ (α : List Nat) (γ : List Nat), α.length ≤ N →
      rawCoeff (wittDiff k [(α, 1)]) γ =
        finSum N (fun i => if trim (monMul α (monPowVar i k)) = trim γ then (monExp α i : Int) else 0) := by
    intro α γ hle
    rw [rawCoeff_wittDiff_single]
    simp only [Int.one_mul]
    have hdiff : ∀ d, finSum (α.length + d) (fun i =>
        if trim (monMul α (monPowVar i k)) = trim γ then (monExp α i : Int) else 0) =
        finSum α.length (fun i =>
          if trim (monMul α (monPowVar i k)) = trim γ then (monExp α i : Int) else 0) := by
      intro d
      induction d with
      | zero => rfl
      | succ d ihd =>
          rw [← Nat.add_assoc, finSum]
          have h0 : monExp α (α.length + d) = 0 := monExp_of_length_le (by omega)
          rw [h0, Int.ofNat_zero]
          have hite : (if trim (monMul α (monPowVar (α.length + d) k)) = trim γ then (0 : Int) else 0) = 0 := by
            split <;> rfl
          rw [hite, add_zero, ihd]
    have hNeq : N = α.length + (N - α.length) := by omega
    rw [hNeq, hdiff (N - α.length)]
  have hshift_left : ∀ (γ₁ γ₂ : List Nat), γ₂.length ≤ N →
      rawCoeff (polyMul [(γ₁, 1)] (wittDiff k [(γ₂, 1)])) β =
        finSum N (fun i =>
          if trim (monMul (monMul γ₁ γ₂) (monPowVar i k)) = trim β then (monExp γ₂ i : Int) else 0) := by
    intro γ₁ γ₂ hle
    rw [rawCoeff_polyMul_single_left]
    have hmap : ∀ (P : RawPoly),
        rawCoeff (P.map (fun p => (monMul γ₁ p.1, 1 * p.2))) β =
          rawCoeff (P.map (fun p => (monMul γ₁ p.1, p.2))) β := by
      intro P; induction P with
      | nil => rfl
      | cons p rest _ => simp only [List.map_cons, rawCoeff, Int.one_mul]
    rw [hmap]
    have hfold : ∀ (l : List Nat),
        rawCoeff ((l.foldr (fun i acc =>
            polyAdd (polyMul [(monPowVar i (k + 1), 1)] (polyPartial i [(γ₂, 1)])) acc) polyZero).map
          (fun p => (monMul γ₁ p.1, p.2))) β =
        listSumR (l.map (fun i =>
          if trim (monMul (monMul γ₁ γ₂) (monPowVar i k)) = trim β then (monExp γ₂ i : Int) else 0)) := by
      intro l
      induction l with
      | nil => rfl
      | cons i rest ih =>
          simp only [List.foldr_cons]
          change rawCoeff (polyAdd
            ((polyMul [(monPowVar i (k + 1), 1)] (polyPartial i [(γ₂, 1)])).map (fun p => (monMul γ₁ p.1, p.2)))
            ((rest.foldr (fun i acc => polyAdd (polyMul [(monPowVar i (k + 1), 1)] (polyPartial i [(γ₂, 1)])) acc) polyZero).map
              (fun p => (monMul γ₁ p.1, p.2)))) β = _
          rw [rawCoeff_polyAdd, ih, List.map_cons, listSumR]
          congr 1
          unfold polyPartial polyMul
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
                     rawCoeff_single, Int.one_mul]
          by_cases ha : monExp γ₂ i = 0
          · rw [ha, Int.ofNat_zero]; split <;> split <;> rfl
          · have htr : trim (monMul γ₁ (monMul (monPowVar i (k + 1)) (monDec γ₂ i))) =
                trim (monMul (monMul γ₁ γ₂) (monPowVar i k)) := by
              refine (trim_eq_iff _ _).2 (fun j => ?_)
              rw [monExp_monMul, monExp_monMul, monExp_monMul, monExp_monMul,
                  monExp_monPowVar, monExp_monPowVar, monExp_monDec]
              by_cases hji : j = i
              · subst hji; rw [if_pos rfl, if_pos rfl, if_pos rfl]; omega
              · rw [if_neg hji, if_neg hji, if_neg hji]; omega
            rw [htr]
    unfold wittDiff
    have hmax : polyMaxVar [(γ₂, 1)] = γ₂.length := by simp only [polyMaxVar, Nat.max_zero]
    rw [hmax, hfold, listSumR_range_eq_finSum]
    have hdiff : ∀ d, finSum (γ₂.length + d) (fun i =>
        if trim (monMul (monMul γ₁ γ₂) (monPowVar i k)) = trim β then (monExp γ₂ i : Int) else 0) =
        finSum γ₂.length (fun i =>
          if trim (monMul (monMul γ₁ γ₂) (monPowVar i k)) = trim β then (monExp γ₂ i : Int) else 0) := by
      intro d
      induction d with
      | zero => rfl
      | succ d ihd =>
          rw [← Nat.add_assoc, finSum]
          have h0 : monExp γ₂ (γ₂.length + d) = 0 := monExp_of_length_le (by omega)
          rw [h0, Int.ofNat_zero]
          have hite : (if trim (monMul (monMul γ₁ γ₂) (monPowVar (γ₂.length + d) k)) = trim β then (0 : Int) else 0) = 0 := by
            split <;> rfl
          rw [hite, add_zero, ihd]
    have hNeq : N = γ₂.length + (N - γ₂.length) := by omega
    rw [hNeq, hdiff (N - γ₂.length)]
  have hmul_comm : PolyEq (polyMul (wittDiff k [(α₁, 1)]) [(α₂, 1)])
      (polyMul [(α₂, 1)] (wittDiff k [(α₁, 1)])) := by
    intro m
    exact congrArg (fun q => infCoeff q m) (infMul_comm (infMk (wittDiff k [(α₁, 1)])) (infMk [(α₂, 1)]))
  rw [rawCoeff_polyAdd, hsingle_ext (monMul α₁ α₂) β (by omega),
      hshift_left α₁ α₂ (by omega), hmul_comm β, hshift_left α₂ α₁ (by omega), ← finSum_add]
  refine finSum_congr (fun i _ => ?_)
  rw [monMul_comm α₂ α₁, monExp_monMul]
  by_cases h : trim (monMul (monMul α₁ α₂) (monPowVar i k)) = trim β
  · rw [if_pos h, if_pos h, if_pos h]
    change ((monExp α₁ i + monExp α₂ i : Nat) : Int) = (monExp α₂ i : Int) + (monExp α₁ i : Int)
    omega
  · rw [if_neg h, if_neg h, if_neg h, Int.add_zero]

private theorem sOp_monVar_eq_wittDiff_mon (k : Nat) (hk : 1 ≤ k) (α : List Nat) :
    PolyEq (sOp (monVar (k - 1)) [(α, 1)]) (wittDiff k [(α, 1)]) := by
  suffices h : ∀ n α, listSum α = n → PolyEq (sOp (monVar (k - 1)) [(α, 1)]) (wittDiff k [(α, 1)]) from
    h (listSum α) α rfl
  intro n
  induction n with
  | zero =>
      intro α hsum
      have htr : trim α = [] := by
        refine (trim_eq_nil_iff α).2 (fun i => ?_)
        have hle : monExp α i ≤ listSum α := by
          clear hsum
          induction α generalizing i with
          | nil => exact Nat.le_refl 0
          | cons a l ih =>
              cases i with
              | zero => simp only [monExp, List.getD_cons_zero, listSum]; omega
              | succ i =>
                  simp only [monExp_cons_succ, listSum]
                  have := ih i; omega
        omega
      have h1 : PolyEq [(α, 1)] [([], 1)] := by
        intro β; rw [rawCoeff_single, rawCoeff_single, htr]; rfl
      intro β
      rw [sOp_congr rfl h1 β, sOp_monVar_const (k - 1) β, rawCoeff_wittDiff_single]
      change 0 = _
      symm
      rw [finSum_congr (g₂ := fun _ => (0 : Int)) (fun i _ => by
        have h0 : monExp α i = 0 := by rw [← monExp_trim, htr]; rfl
        rw [h0, Int.ofNat_zero, Int.mul_zero]
        split <;> rfl)]
      exact finSum_zero α.length
  | succ n ih =>
      intro α hsum
      have hex : ∃ i, 1 ≤ monExp α i := by
        clear ih
        induction α with
        | nil => simp only [listSum] at hsum; omega
        | cons a l ihl =>
            simp only [listSum] at hsum
            by_cases ha : a = 0
            · rcases ihl (by omega) with ⟨i, hi⟩
              exact ⟨i + 1, by rw [monExp_cons_succ]; exact hi⟩
            · exact ⟨0, by change 1 ≤ a; omega⟩
      rcases hex with ⟨i, hi⟩
      let α' := monDec α i
      have hmul : trim α = monMul (monVar i) α' := by
        rw [← trim_monMul]
        refine (trim_eq_iff α (monMul (monVar i) α')).2 (fun j => ?_)
        rw [monExp_monMul, monExp_monVar, monExp_monDec]
        by_cases hji : j = i
        · subst hji; rw [if_pos rfl, if_pos rfl]; omega
        · rw [if_neg hji, if_neg hji]; omega
      have hsum' : listSum α' = n := by
        have h1 : listSum (monMul (monVar i) α') = listSum (monVar i) + listSum α' := listSum_monMul _ _
        rw [← hmul, listSum_trim, listSum_monVar] at h1
        omega
      have hpeq : PolyEq [(α, 1)] (polyMul (polyVar i) [(α', 1)]) := by
        intro β
        unfold polyVar
        rw [rawCoeff_single, rawCoeff_polyMul_single_left]
        simp only [List.map_cons, List.map_nil, rawCoeff_single, Int.one_mul, trim_monMul, hmul]
      have hvar : PolyEq (sOp (monVar (k - 1)) (polyVar i)) (wittDiff k (polyVar i)) := by
        intro β
        rw [sOp_monVar_polyVar i k hk β]
        unfold polyVar
        rw [rawCoeff_wittDiff_single]
        have hlen : (monVar i).length = i + 1 := monPowVar_length i 1 (by omega)
        rw [hlen, finSum_eq_single (Nat.lt_succ_self i)]
        · rw [monExp_monVar, if_pos rfl, Int.ofNat_one, Int.mul_one, rawCoeff_single, trim_monPowVar]
          have htrm : trim (monMul (monVar i) (monPowVar i k)) = monPowVar i (k + 1) := by
            rw [← trim_monPowVar i (k + 1)]
            refine (trim_eq_iff _ _).2 (fun j => ?_)
            rw [monExp_monMul, monExp_monVar, monExp_monPowVar, monExp_monPowVar]
            by_cases hji : j = i
            · subst hji; rw [if_pos rfl, if_pos rfl, if_pos rfl]; omega
            · rw [if_neg hji, if_neg hji, if_neg hji]
          rw [htrm]
        · intro j _ hne
          rw [monExp_monVar, if_neg hne, Int.ofNat_zero, Int.mul_zero]
          split <;> rfl
      have h1 : PolyEq (sOp (monVar (k - 1)) [(α, 1)])
          (polyAdd (polyMul (polyVar i) (sOp (monVar (k - 1)) [(α', 1)]))
            (polyMul (sOp (monVar (k - 1)) (polyVar i)) [(α', 1)])) :=
        polyEq_trans (sOp_congr rfl hpeq) (sOp_leibniz (k - 1) (polyVar i) [(α', 1)])
      have h2 : PolyEq (polyAdd (polyMul (polyVar i) (sOp (monVar (k - 1)) [(α', 1)]))
            (polyMul (sOp (monVar (k - 1)) (polyVar i)) [(α', 1)]))
          (polyAdd (polyMul (polyVar i) (wittDiff k [(α', 1)]))
            (polyMul (wittDiff k (polyVar i)) [(α', 1)])) :=
        polyAdd_congr (polyMul_congr (polyEq_refl _) (ih α' hsum'))
          (polyMul_congr hvar (polyEq_refl _))
      have h3 : PolyEq (wittDiff k [(monMul (monVar i) α', 1)])
          (polyAdd (polyMul (polyVar i) (wittDiff k [(α', 1)]))
            (polyMul (wittDiff k (polyVar i)) [(α', 1)])) :=
        wittDiff_monMul_single k (monVar i) α'
      have h4 : PolyEq (wittDiff k [(α, 1)]) (wittDiff k [(monMul (monVar i) α', 1)]) := by
        intro β
        rw [rawCoeff_wittDiff_single, rawCoeff_wittDiff_single]
        let M := max α.length (monMul (monVar i) α').length
        have hext : ∀ (γ : List Nat), γ.length ≤ M →
            finSum γ.length (fun t => if trim (monMul γ (monPowVar t k)) = trim β then 1 * (monExp γ t : Int) else 0) =
            finSum M (fun t => if trim (monMul γ (monPowVar t k)) = trim β then 1 * (monExp γ t : Int) else 0) := by
          intro γ hle
          have hd : ∀ d, finSum (γ.length + d) (fun t =>
              if trim (monMul γ (monPowVar t k)) = trim β then 1 * (monExp γ t : Int) else 0) =
              finSum γ.length (fun t =>
                if trim (monMul γ (monPowVar t k)) = trim β then 1 * (monExp γ t : Int) else 0) := by
            intro d
            induction d with
            | zero => rfl
            | succ d ihd =>
                rw [← Nat.add_assoc, finSum]
                have h0 : monExp γ (γ.length + d) = 0 := monExp_of_length_le (by omega)
                rw [h0, Int.ofNat_zero, Int.mul_zero]
                have hite : (if trim (monMul γ (monPowVar (γ.length + d) k)) = trim β then (0 : Int) else 0) = 0 := by
                  split <;> rfl
                rw [hite, add_zero, ihd]
          have hMeq : M = γ.length + (M - γ.length) := by omega
          rw [hMeq, hd (M - γ.length)]
        rw [hext α (by omega), hext (monMul (monVar i) α') (by omega)]
        refine finSum_congr (fun t _ => ?_)
        have hme : monExp α t = monExp (monMul (monVar i) α') t := by
          rw [← monExp_trim, hmul]
        have hmm : monMul α (monPowVar t k) = monMul (monMul (monVar i) α') (monPowVar t k) := by
          rw [← monMul_trim_left, hmul]
        rw [hme, hmm]
      exact polyEq_trans (polyEq_trans h1 h2) (polyEq_trans (polyEq_symm h3) (polyEq_symm h4))

private theorem sOp_monVar_eq_wittDiff (k : Nat) (P : RawPoly) (hk : 1 ≤ k) :
    PolyEq (sOp (monVar (k - 1)) P) (wittDiff k P) := by
  induction P with
  | nil =>
      intro β; rfl
  | cons p rest ih =>
      have hP : (p :: rest : RawPoly) = polyAdd (polySmul p.2 [(p.1, 1)]) rest := by
        simp only [polySmul, List.map_cons, List.map_nil, Int.mul_one, polyAdd, List.cons_append, List.nil_append]
      rw [hP]
      refine polyEq_trans (sOp_add (monVar (k - 1)) _ _) ?_
      refine polyEq_trans (polyAdd_congr
        (polyEq_trans (sOp_smul (monVar (k - 1)) p.2 [(p.1, 1)])
          (polySmul_congr p.2 (sOp_monVar_eq_wittDiff_mon k hk p.1)))
        ih) ?_
      exact polyEq_symm (polyEq_trans (wittDiff_add k _ _)
        (polyAdd_congr (wittDiff_smul k p.2 [(p.1, 1)]) (polyEq_refl _)))

-- ============================================================================
-- Quadratic Landweber-Novikov Composition Laws & Witt Lie Bracket
-- ============================================================================

private theorem sOp_monPowVar2_mul (j : Nat) (P Q : RawPoly) :
    PolyEq (sOp (monPowVar j 2) (polyMul P Q))
      (polyAdd (polyMul P (sOp (monPowVar j 2) Q))
        (polyAdd (polyMul (sOp (monVar j) P) (sOp (monVar j) Q))
          (polyMul (sOp (monPowVar j 2) P) Q))) := by
  have hsp : splitPairs (monPowVar j 2) =
      [(List.replicate j 0 ++ [0], monPowVar j 2),
       (monVar j, monVar j),
       (monPowVar j 2, List.replicate j 0 ++ [0])] := by
    unfold monVar monPowVar
    rw [if_neg (by omega), if_neg (by omega), splitPairs_replicate_zero]
    rfl
  intro β
  rw [sOp_cartan (monPowVar j 2) P Q β, hsp]
  simp only [List.foldr_cons, List.foldr_nil, rawCoeff_polyAdd]
  have hzero : rawCoeff polyZero β = 0 := rfl
  rw [hzero, Int.add_zero]
  have htr : trim (List.replicate j 0 ++ [0]) = trim [] := by
    rw [← replicate_succ_eq_append, trim_replicate_zero]; rfl
  have hP0 : PolyEq (sOp (List.replicate j 0 ++ [0]) P) P :=
    polyEq_trans (sOp_congr htr (polyEq_refl P)) (sOp_nil P)
  have hQ0 : PolyEq (sOp (List.replicate j 0 ++ [0]) Q) Q :=
    polyEq_trans (sOp_congr htr (polyEq_refl Q)) (sOp_nil Q)
  rw [polyMul_congr hP0 (polyEq_refl _) β, polyMul_congr (polyEq_refl _) hQ0 β]

private theorem sOp_monMul_twoVars_mul {j k : Nat} (hne : j ≠ k) (P Q : RawPoly) :
    PolyEq (sOp (monMul (monVar j) (monVar k)) (polyMul P Q))
      (polyAdd (polyMul P (sOp (monMul (monVar j) (monVar k)) Q))
        (polyAdd (polyMul (sOp (monVar k) P) (sOp (monVar j) Q))
          (polyAdd (polyMul (sOp (monVar j) P) (sOp (monVar k) Q))
            (polyMul (sOp (monMul (monVar j) (monVar k)) P) Q)))) := by
  have hlt_case : ∀ a b, a < b →
      PolyEq (sOp (monMul (monVar a) (monVar b)) (polyMul P Q))
        (polyAdd (polyMul P (sOp (monMul (monVar a) (monVar b)) Q))
          (polyAdd (polyMul (sOp (monVar b) P) (sOp (monVar a) Q))
            (polyAdd (polyMul (sOp (monVar a) P) (sOp (monVar b) Q))
              (polyMul (sOp (monMul (monVar a) (monVar b)) P) Q)))) := by
    intro a b hab
    let d := b - a - 1
    let ω0 : List Nat := List.replicate a 0 ++ (1 :: (List.replicate d 0 ++ [1]))
    have hω0 : trim ω0 = monMul (monVar a) (monVar b) := by
      rw [← trim_monMul]
      refine (trim_eq_iff ω0 (monMul (monVar a) (monVar b))).2 (fun t => ?_)
      rw [monExp_monMul, monExp_monVar, monExp_monVar]
      have hget : monExp ω0 t = (if t = a then 1 else 0) + (if t = b then 1 else 0) := by
        unfold ω0 monExp
        rw [List.getD_eq_getElem?_getD]
        by_cases hta : t < a
        · have h1 : t < (List.replicate a 0).length := by rw [List.length_replicate]; exact hta
          rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some,
              List.getElem_replicate, if_neg (by omega), if_neg (by omega)]
        · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
          by_cases hteq : t = a
          · subst hteq
            rw [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
                if_pos rfl, if_neg (by omega)]
          · have hgt : ∃ r, t - a = r + 1 := ⟨t - a - 1, by omega⟩
            rcases hgt with ⟨r, hr⟩
            rw [hr, List.getElem?_cons_succ]
            by_cases hrd : r < d
            · have h1 : r < (List.replicate d 0).length := by rw [List.length_replicate]; exact hrd
              rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some,
                  List.getElem_replicate, if_neg hteq, if_neg (by omega)]
            · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
              by_cases htb : t = b
              · have hzero : r - d = 0 := by omega
                rw [hzero, List.getElem?_cons_zero, Option.getD_some,
                    if_neg hteq, if_pos htb]
              · have hge1 : r - d ≥ 1 := by omega
                rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega),
                    Option.getD_none, if_neg hteq, if_neg htb]
      exact hget
    have hsp : splitPairs ω0 =
        [(List.replicate a 0 ++ (0 :: (List.replicate d 0 ++ [0])),
          List.replicate a 0 ++ (1 :: (List.replicate d 0 ++ [1]))),
         (List.replicate a 0 ++ (0 :: (List.replicate d 0 ++ [1])),
          List.replicate a 0 ++ (1 :: (List.replicate d 0 ++ [0]))),
         (List.replicate a 0 ++ (1 :: (List.replicate d 0 ++ [0])),
          List.replicate a 0 ++ (0 :: (List.replicate d 0 ++ [1]))),
         (List.replicate a 0 ++ (1 :: (List.replicate d 0 ++ [1])),
          List.replicate a 0 ++ (0 :: (List.replicate d 0 ++ [0])))] := by
      unfold ω0
      rw [splitPairs_replicate_zero]
      have h1 : splitPairs (1 :: (List.replicate d 0 ++ [1])) =
          [(0 :: (List.replicate d 0 ++ [0]), 1 :: (List.replicate d 0 ++ [1])),
           (0 :: (List.replicate d 0 ++ [1]), 1 :: (List.replicate d 0 ++ [0])),
           (1 :: (List.replicate d 0 ++ [0]), 0 :: (List.replicate d 0 ++ [1])),
           (1 :: (List.replicate d 0 ++ [1]), 0 :: (List.replicate d 0 ++ [0]))] := by
        simp only [splitPairs]
        have hr2 : List.range 2 = [0, 1] := rfl
        rw [hr2, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            splitPairs_replicate_zero]
        rfl
      rw [h1]
      rfl
    have htr0 : trim (List.replicate a 0 ++ (0 :: (List.replicate d 0 ++ [0]))) = trim [] := by
      change trim (List.replicate a 0 ++ (0 :: (List.replicate d 0 ++ [0]))) = []
      refine (trim_eq_nil_iff _).2 (fun t => ?_)
      unfold monExp; rw [List.getD_eq_getElem?_getD]
      by_cases hta : t < a
      · have h1 : t < (List.replicate a 0).length := by rw [List.length_replicate]; exact hta
        rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some, List.getElem_replicate]
      · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
        cases hta' : t - a with
        | zero => rfl
        | succ r =>
            rw [List.getElem?_cons_succ]
            by_cases hrd : r < d
            · have h1 : r < (List.replicate d 0).length := by rw [List.length_replicate]; exact hrd
              rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some, List.getElem_replicate]
            · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
              cases hrb : r - d with
              | zero => rfl
              | succ u =>
                  rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega), Option.getD_none]
    have htr_a : trim (List.replicate a 0 ++ (1 :: (List.replicate d 0 ++ [0]))) = trim (monVar a) := by
      refine (trim_eq_iff _ _).2 (fun t => ?_)
      rw [monExp_monVar]
      unfold monExp; rw [List.getD_eq_getElem?_getD]
      by_cases hta : t < a
      · have h1 : t < (List.replicate a 0).length := by rw [List.length_replicate]; exact hta
        rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some,
            List.getElem_replicate, if_neg (by omega)]
      · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
        by_cases hteq : t = a
        · subst hteq; rw [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, if_pos rfl]
        · have hgt : ∃ r, t - a = r + 1 := ⟨t - a - 1, by omega⟩
          rcases hgt with ⟨r, hr⟩
          rw [hr, List.getElem?_cons_succ, if_neg hteq]
          by_cases hrd : r < d
          · have h1 : r < (List.replicate d 0).length := by rw [List.length_replicate]; exact hrd
            rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some, List.getElem_replicate]
          · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
            cases r - d with
            | zero => rfl
            | succ u => rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega), Option.getD_none]
    have htr_b : trim (List.replicate a 0 ++ (0 :: (List.replicate d 0 ++ [1]))) = trim (monVar b) := by
      refine (trim_eq_iff _ _).2 (fun t => ?_)
      rw [monExp_monVar]
      unfold monExp; rw [List.getD_eq_getElem?_getD]
      by_cases hta : t < a
      · have h1 : t < (List.replicate a 0).length := by rw [List.length_replicate]; exact hta
        rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some,
            List.getElem_replicate, if_neg (by omega)]
      · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
        by_cases hteq : t = a
        · subst hteq; rw [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, if_neg (by omega)]
        · have hgt : ∃ r, t - a = r + 1 := ⟨t - a - 1, by omega⟩
          rcases hgt with ⟨r, hr⟩
          rw [hr, List.getElem?_cons_succ]
          by_cases hrd : r < d
          · have h1 : r < (List.replicate d 0).length := by rw [List.length_replicate]; exact hrd
            rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some,
                List.getElem_replicate, if_neg (by omega)]
          · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
            by_cases htb : t = b
            · have hz : r - d = 0 := by omega
              rw [hz, List.getElem?_cons_zero, Option.getD_some, if_pos htb]
            · have hge1 : r - d ≥ 1 := by omega
              rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega),
                  Option.getD_none, if_neg htb]
    intro β
    have hcongr0 : rawCoeff (sOp (monMul (monVar a) (monVar b)) (polyMul P Q)) β =
        rawCoeff (sOp ω0 (polyMul P Q)) β :=
      sOp_congr (by rw [trim_monMul, hω0]) (polyEq_refl _) β
    rw [hcongr0, sOp_cartan ω0 P Q β, hsp]
    simp only [List.foldr_cons, List.foldr_nil, rawCoeff_polyAdd]
    have hzero : rawCoeff polyZero β = 0 := rfl
    rw [hzero, Int.add_zero]
    have hP0 : PolyEq (sOp (List.replicate a 0 ++ (0 :: (List.replicate d 0 ++ [0]))) P) P :=
      polyEq_trans (sOp_congr htr0 (polyEq_refl P)) (sOp_nil P)
    have hQ0 : PolyEq (sOp (List.replicate a 0 ++ (0 :: (List.replicate d 0 ++ [0]))) Q) Q :=
      polyEq_trans (sOp_congr htr0 (polyEq_refl Q)) (sOp_nil Q)
    have hPa := sOp_congr htr_a (polyEq_refl P)
    have hQa := sOp_congr htr_a (polyEq_refl Q)
    have hPb := sOp_congr htr_b (polyEq_refl P)
    have hQb := sOp_congr htr_b (polyEq_refl Q)
    have hPab : PolyEq (sOp ω0 P) (sOp (monMul (monVar a) (monVar b)) P) :=
      sOp_congr (by rw [hω0, trim_monMul]) (polyEq_refl P)
    have hQab : PolyEq (sOp ω0 Q) (sOp (monMul (monVar a) (monVar b)) Q) :=
      sOp_congr (by rw [hω0, trim_monMul]) (polyEq_refl Q)
    rw [polyMul_congr hP0 hQab β, polyMul_congr hPb hQa β,
        polyMul_congr hPa hQb β, polyMul_congr hPab hQ0 β]
  by_cases hlt : j < k
  · exact hlt_case j k hlt
  · have hgt : k < j := by omega
    intro β
    rw [monMul_comm (monVar j) (monVar k), hlt_case k j hgt β]
    simp only [rawCoeff_polyAdd]
    omega

private theorem sOp_monVar_monPowVar (j i e : Nat) (hj : 1 ≤ j) (he : 1 ≤ e) :
    PolyEq (sOp (monVar (j - 1)) [(monPowVar i e, 1)]) [(monPowVar i (e + j), (e : Int))] := by
  intro β
  rw [sOp_monVar_eq_wittDiff j [(monPowVar i e, 1)] hj β, rawCoeff_wittDiff_single,
      monPowVar_length i e (by omega), finSum_eq_single (Nat.lt_succ_self i)]
  · rw [monExp_monPowVar, if_pos rfl, Int.one_mul, rawCoeff_single, trim_monPowVar]
    have htr : trim (monMul (monPowVar i e) (monPowVar i j)) = monPowVar i (e + j) := by
      rw [← trim_monPowVar i (e + j)]
      refine (trim_eq_iff _ _).2 (fun t => ?_)
      rw [monExp_monMul, monExp_monPowVar, monExp_monPowVar, monExp_monPowVar]
      by_cases hti : t = i
      · subst hti; rw [if_pos rfl, if_pos rfl, if_pos rfl]
      · rw [if_neg hti, if_neg hti, if_neg hti]
    rw [htr]
  · intro t _ hne
    rw [monExp_monPowVar, if_neg hne, Int.ofNat_zero, Int.mul_zero]
    split <;> rfl

-- Quadratic relation 1: s_{e_j} ∘ s_{e_j} = 2 s_{2 e_j} + (j + 1) s_{e_{2j}}
private theorem sOp_quad_same (j : Nat) (P : RawPoly) (hj : 1 ≤ j) :
    PolyEq (sOp (monVar (j - 1)) (sOp (monVar (j - 1)) P))
      (polyAdd (polySmul 2 (sOp (monPowVar (j - 1) 2) P))
        (polySmul (j + 1 : Int) (sOp (monVar (2 * j - 1)) P))) := by
  have hmon : ∀ n α, listSum α = n →
      PolyEq (sOp (monVar (j - 1)) (sOp (monVar (j - 1)) [(α, 1)]))
        (polyAdd (polySmul 2 (sOp (monPowVar (j - 1) 2) [(α, 1)]))
          (polySmul (j + 1 : Int) (sOp (monVar (2 * j - 1)) [(α, 1)]))) := by
    intro n
    induction n with
    | zero =>
        intro α hsum
        have htr : trim α = [] := by
          refine (trim_eq_nil_iff α).2 (fun i => ?_)
          have hle : monExp α i ≤ listSum α := by
            clear hsum
            induction α generalizing i with
            | nil => exact Nat.le_refl 0
            | cons a l ih =>
                cases i with
                | zero => simp only [monExp, List.getD_cons_zero, listSum]; omega
                | succ i => simp only [monExp_cons_succ, listSum]; have := ih i; omega
          omega
        have h1 : PolyEq [(α, 1)] [([], 1)] := by
          intro β; rw [rawCoeff_single, rawCoeff_single, htr]; rfl
        have hconst_zero : ∀ ω, trim ω ≠ [] → PolyEq (sOp ω [([], 1)]) polyZero := by
          intro ω hω β
          rw [rawCoeff_sOp]
          change infCoeff (((1 : Int) : InfPoly) * monPullbackCoeff uSeries [] β + 0) ω = 0
          rw [intCast_one_eq, one_mul, add_zero]
          by_cases hβ : trim β = []
          · rw [← monPullbackCoeff_trim_right, hβ]
            change infCoeff (1 : InfPoly) ω = 0
            rw [infCoeff_one, if_neg hω]
          · have hpos : ∃ i, i < β.length ∧ monExp β i ≠ 0 := by
              have hsearch : ∀ m, (∀ i, i < m → monExp β i = 0) ∨ ∃ i, i < m ∧ monExp β i ≠ 0 := by
                intro m
                induction m with
                | zero => exact Or.inl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
                | succ m ihm =>
                    rcases ihm with h0 | ⟨i, hi, hne⟩
                    · by_cases hc : monExp β m = 0
                      · exact Or.inl (fun i hi => by
                          by_cases him : i = m
                          · subst him; exact hc
                          · exact h0 i (by omega))
                      · exact Or.inr ⟨m, Nat.lt_succ_self m, hc⟩
                    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hne⟩
              rcases hsearch β.length with h0 | hex
              · exfalso; apply hβ
                refine (trim_eq_nil_iff β).2 (fun i => ?_)
                by_cases hi : i < β.length
                · exact h0 i hi
                · exact monExp_of_length_le (by omega)
              · exact hex
            rcases hpos with ⟨i, hi, hne⟩
            have hpz : ∀ m (g : Nat → InfPoly), (∃ t, t < m ∧ g t = 0) → finProd m g = 0 := by
              intro m g
              induction m with
              | zero => rintro ⟨t, ht, _⟩; exact False.elim (Nat.not_lt_zero t ht)
              | succ m ihm =>
                  rintro ⟨t, ht, hgt⟩
                  simp only [finProd]
                  by_cases htm : t = m
                  · subst htm; rw [hgt, mul_zero]
                  · rw [ihm ⟨t, by omega, hgt⟩, zero_mul]
            have hpb0 : monPullbackCoeff uSeries [] β = 0 := by
              unfold monPullbackCoeff
              refine hpz _ _ ⟨i, by simp only [List.length_nil]; omega, ?_⟩
              change (if 0 ≤ monExp β i then powCoeff uSeries 0 (monExp β i - 0) else 0) = 0
              rw [if_pos (Nat.zero_le _), Nat.sub_zero]
              cases hbi : monExp β i with
              | zero => exact False.elim (hne hbi)
              | succ d => rfl
            rw [hpb0, infCoeff_zero]
        have hne1 : trim (monPowVar (j - 1) 2) ≠ [] := by
          rw [trim_monPowVar]; intro h0; have := congrArg listSum h0
          rw [listSum_monPowVar] at this; simp only [listSum] at this; omega
        have hne2 : trim (monVar (2 * j - 1)) ≠ [] := by
          rw [trim_monVar]; intro h0; have := congrArg listSum h0
          rw [listSum_monVar] at this; simp only [listSum] at this; omega
        intro β
        rw [sOp_congr rfl (polyEq_trans (sOp_congr rfl h1) (sOp_monVar_const (j - 1))) β,
            rawCoeff_polyAdd, rawCoeff_polySmul, rawCoeff_polySmul,
            sOp_congr rfl h1 β, sOp_congr rfl h1 β,
            hconst_zero _ hne1 β, hconst_zero _ hne2 β]
        rfl
    | succ n ih =>
        intro α hsum
        have hex : ∃ i, 1 ≤ monExp α i := by
          clear ih
          induction α with
          | nil => simp only [listSum] at hsum; omega
          | cons a l ihl =>
              simp only [listSum] at hsum
              by_cases ha : a = 0
              · rcases ihl (by omega) with ⟨i, hi⟩
                exact ⟨i + 1, by rw [monExp_cons_succ]; exact hi⟩
              · exact ⟨0, by change 1 ≤ a; omega⟩
        rcases hex with ⟨i, hi⟩
        let α' := monDec α i
        have hmul : trim α = monMul (monVar i) α' := by
          rw [← trim_monMul]
          refine (trim_eq_iff α (monMul (monVar i) α')).2 (fun t => ?_)
          rw [monExp_monMul, monExp_monVar, monExp_monDec]
          by_cases hti : t = i
          · subst hti; rw [if_pos rfl, if_pos rfl]; omega
          · rw [if_neg hti, if_neg hti]; omega
        have hsum' : listSum α' = n := by
          have h1 : listSum (monMul (monVar i) α') = listSum (monVar i) + listSum α' := listSum_monMul _ _
          rw [← hmul, listSum_trim, listSum_monVar] at h1
          omega
        have hpeq : PolyEq [(α, 1)] (polyMul (polyVar i) [(α', 1)]) := by
          intro β
          unfold polyVar
          rw [rawCoeff_single, rawCoeff_polyMul_single_left]
          simp only [List.map_cons, List.map_nil, rawCoeff_single, Int.one_mul, trim_monMul, hmul]
        have hvar : PolyEq (sOp (monVar (j - 1)) (sOp (monVar (j - 1)) (polyVar i)))
            (polyAdd (polySmul 2 (sOp (monPowVar (j - 1) 2) (polyVar i)))
              (polySmul (j + 1 : Int) (sOp (monVar (2 * j - 1)) (polyVar i)))) := by
          intro β
          rw [sOp_congr rfl (sOp_monVar_polyVar i j hj) β,
              sOp_monVar_monPowVar j i (j + 1) hj (by omega) β,
              rawCoeff_polyAdd, rawCoeff_polySmul, rawCoeff_polySmul,
              sOp_ge_two_polyVar i (monPowVar (j - 1) 2) (by rw [listSum_monPowVar]; omega) β,
              sOp_monVar_polyVar i (2 * j) (by omega) β]
          have h0 : rawCoeff polyZero β = 0 := rfl
          rw [h0, Int.mul_zero, Int.zero_add, rawCoeff_single, rawCoeff_single]
          have hdeg : j + 1 + j = 2 * j + 1 := by omega
          rw [hdeg]
          by_cases h : trim (monPowVar i (2 * j + 1)) = trim β
          · rw [if_pos h, if_pos h, Int.mul_one]; omega
          · rw [if_neg h, if_neg h, Int.mul_zero]
        let A : RawPoly := polyVar i
        let B : RawPoly := [(α', 1)]
        let s1 := sOp (monVar (j - 1))
        let s2 := sOp (monPowVar (j - 1) 2)
        let s2j := sOp (monVar (2 * j - 1))
        have hlhs : PolyEq (s1 (s1 [(α, 1)]))
            (polyAdd
              (polyAdd (polyMul A (s1 (s1 B))) (polyMul (s1 A) (s1 B)))
              (polyAdd (polyMul (s1 A) (s1 B)) (polyMul (s1 (s1 A)) B))) := by
          refine polyEq_trans (sOp_congr rfl (polyEq_trans (sOp_congr rfl hpeq) (sOp_leibniz (j - 1) A B))) ?_
          refine polyEq_trans (sOp_add (monVar (j - 1)) _ _) ?_
          exact polyAdd_congr (sOp_leibniz (j - 1) A (s1 B)) (sOp_leibniz (j - 1) (s1 A) B)
        have hrhs : PolyEq (polyAdd (polySmul 2 (s2 [(α, 1)])) (polySmul (j + 1 : Int) (s2j [(α, 1)])))
            (polyAdd
              (polySmul 2 (polyAdd (polyMul A (s2 B)) (polyAdd (polyMul (s1 A) (s1 B)) (polyMul (s2 A) B))))
              (polySmul (j + 1 : Int) (polyAdd (polyMul A (s2j B)) (polyMul (s2j A) B)))) := by
          exact polyAdd_congr
            (polySmul_congr 2 (polyEq_trans (sOp_congr rfl hpeq) (sOp_monPowVar2_mul (j - 1) A B)))
            (polySmul_congr (j + 1 : Int) (polyEq_trans (sOp_congr rfl hpeq) (sOp_leibniz (2 * j - 1) A B)))
        have hihB := ih α' hsum'
        intro β
        rw [hlhs β, hrhs β]
        have hmulA : rawCoeff (polyMul A (s1 (s1 B))) β =
            2 * rawCoeff (polyMul A (s2 B)) β + (j + 1 : Int) * rawCoeff (polyMul A (s2j B)) β := by
          rw [polyMul_congr (polyEq_refl A) hihB β, rawCoeff_polyMul_splitPairs]
          rw [rawCoeff_polyMul_splitPairs, rawCoeff_polyMul_splitPairs,
              listSumR_mul_left, listSumR_mul_left, List.map_map, List.map_map, ← listSumR_map_add]
          refine listSumR_congr _ _ _ (fun p _ => ?_)
          simp only [Function.comp_def, rawCoeff_polyAdd, rawCoeff_polySmul]
          rw [Int.mul_add, ← Int.mul_assoc (rawCoeff A p.1) 2, Int.mul_comm (rawCoeff A p.1) 2, Int.mul_assoc,
              ← Int.mul_assoc (rawCoeff A p.1) (j + 1 : Int), Int.mul_comm (rawCoeff A p.1) (j + 1 : Int), Int.mul_assoc]
        have hmulB : rawCoeff (polyMul (s1 (s1 A)) B) β =
            2 * rawCoeff (polyMul (s2 A) B) β + (j + 1 : Int) * rawCoeff (polyMul (s2j A) B) β := by
          rw [polyMul_congr hvar (polyEq_refl B) β, rawCoeff_polyMul_splitPairs]
          rw [rawCoeff_polyMul_splitPairs, rawCoeff_polyMul_splitPairs,
              listSumR_mul_left, listSumR_mul_left, List.map_map, List.map_map, ← listSumR_map_add]
          refine listSumR_congr _ _ _ (fun p _ => ?_)
          simp only [Function.comp_def, rawCoeff_polyAdd, rawCoeff_polySmul]
          rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
        simp only [rawCoeff_polyAdd, rawCoeff_polySmul]
        rw [hmulA, hmulB, Int.mul_add (j + 1 : Int)]
        omega
  induction P with
  | nil =>
      intro β
      simp only [rawCoeff_polyAdd, rawCoeff_polySmul]
      rfl
  | cons p rest ih =>
      have hP : (p :: rest : RawPoly) = polyAdd (polySmul p.2 [(p.1, 1)]) rest := by
        simp only [polySmul, List.map_cons, List.map_nil, Int.mul_one, polyAdd, List.cons_append, List.nil_append]
      rw [hP]
      intro β
      rw [sOp_congr rfl (sOp_add (monVar (j - 1)) _ _) β,
          sOp_add (monVar (j - 1)) _ _ β,
          rawCoeff_polyAdd,
          sOp_congr rfl (sOp_smul (monVar (j - 1)) p.2 [(p.1, 1)]) β,
          sOp_smul (monVar (j - 1)) p.2 _ β,
          rawCoeff_polySmul,
          hmon (listSum p.1) p.1 rfl β, ih β,
          rawCoeff_polyAdd, rawCoeff_polyAdd, rawCoeff_polyAdd,
          rawCoeff_polySmul, rawCoeff_polySmul, rawCoeff_polySmul, rawCoeff_polySmul,
          rawCoeff_polySmul, rawCoeff_polySmul,
          sOp_add (monPowVar (j - 1) 2) _ _ β, sOp_add (monVar (2 * j - 1)) _ _ β,
          rawCoeff_polyAdd, rawCoeff_polyAdd,
          sOp_smul (monPowVar (j - 1) 2) p.2 [(p.1, 1)] β,
          sOp_smul (monVar (2 * j - 1)) p.2 [(p.1, 1)] β,
          rawCoeff_polySmul, rawCoeff_polySmul]
      have hlin : ∀ (a b c d e f : Int),
          a * (2 * b + c * d) + (2 * e + c * f) = 2 * (a * b + e) + c * (a * d + f) := by
        intro a b c d e f
        rw [Int.mul_add, Int.mul_add, Int.mul_add, ← Int.mul_assoc a 2, Int.mul_comm a 2, Int.mul_assoc,
            ← Int.mul_assoc a c, Int.mul_comm a c, Int.mul_assoc]
        omega
      exact hlin p.2 _ (j + 1 : Int) _ _ _

-- Quadratic relation 2: s_{e_j} ∘ s_{e_k} = s_{e_j + e_k} + (k + 1) s_{e_{j+k}} for j ≠ k
private theorem sOp_quad_diff (j k : Nat) (P : RawPoly) (hj : 1 ≤ j) (hk : 1 ≤ k) (hne : j ≠ k) :
    PolyEq (sOp (monVar (j - 1)) (sOp (monVar (k - 1)) P))
      (polyAdd (sOp (monMul (monVar (j - 1)) (monVar (k - 1))) P)
        (polySmul (k + 1 : Int) (sOp (monVar (j + k - 1)) P))) := by
  have hne' : j - 1 ≠ k - 1 := by omega
  have hmon : ∀ n α, listSum α = n →
      PolyEq (sOp (monVar (j - 1)) (sOp (monVar (k - 1)) [(α, 1)]))
        (polyAdd (sOp (monMul (monVar (j - 1)) (monVar (k - 1))) [(α, 1)])
          (polySmul (k + 1 : Int) (sOp (monVar (j + k - 1)) [(α, 1)]))) := by
    intro n
    induction n with
    | zero =>
        intro α hsum
        have htr : trim α = [] := by
          refine (trim_eq_nil_iff α).2 (fun i => ?_)
          have hle : monExp α i ≤ listSum α := by
            clear hsum
            induction α generalizing i with
            | nil => exact Nat.le_refl 0
            | cons a l ih =>
                cases i with
                | zero => simp only [monExp, List.getD_cons_zero, listSum]; omega
                | succ i => simp only [monExp_cons_succ, listSum]; have := ih i; omega
          omega
        have h1 : PolyEq [(α, 1)] [([], 1)] := by
          intro β; rw [rawCoeff_single, rawCoeff_single, htr]; rfl
        have hconst_zero : ∀ ω, trim ω ≠ [] → PolyEq (sOp ω [([], 1)]) polyZero := by
          intro ω hω β
          rw [rawCoeff_sOp]
          change infCoeff (((1 : Int) : InfPoly) * monPullbackCoeff uSeries [] β + 0) ω = 0
          rw [intCast_one_eq, one_mul, add_zero]
          by_cases hβ : trim β = []
          · rw [← monPullbackCoeff_trim_right, hβ]
            change infCoeff (1 : InfPoly) ω = 0
            rw [infCoeff_one, if_neg hω]
          · have hpos : ∃ i, i < β.length ∧ monExp β i ≠ 0 := by
              have hsearch : ∀ m, (∀ i, i < m → monExp β i = 0) ∨ ∃ i, i < m ∧ monExp β i ≠ 0 := by
                intro m
                induction m with
                | zero => exact Or.inl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
                | succ m ihm =>
                    rcases ihm with h0 | ⟨i, hi, hne0⟩
                    · by_cases hc : monExp β m = 0
                      · exact Or.inl (fun i hi => by
                          by_cases him : i = m
                          · subst him; exact hc
                          · exact h0 i (by omega))
                      · exact Or.inr ⟨m, Nat.lt_succ_self m, hc⟩
                    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hne0⟩
              rcases hsearch β.length with h0 | hex
              · exfalso; apply hβ
                refine (trim_eq_nil_iff β).2 (fun i => ?_)
                by_cases hi : i < β.length
                · exact h0 i hi
                · exact monExp_of_length_le (by omega)
              · exact hex
            rcases hpos with ⟨i, hi, hne0⟩
            have hpz : ∀ m (g : Nat → InfPoly), (∃ t, t < m ∧ g t = 0) → finProd m g = 0 := by
              intro m g
              induction m with
              | zero => rintro ⟨t, ht, _⟩; exact False.elim (Nat.not_lt_zero t ht)
              | succ m ihm =>
                  rintro ⟨t, ht, hgt⟩
                  simp only [finProd]
                  by_cases htm : t = m
                  · subst htm; rw [hgt, mul_zero]
                  · rw [ihm ⟨t, by omega, hgt⟩, zero_mul]
            have hpb0 : monPullbackCoeff uSeries [] β = 0 := by
              unfold monPullbackCoeff
              refine hpz _ _ ⟨i, by simp only [List.length_nil]; omega, ?_⟩
              change (if 0 ≤ monExp β i then powCoeff uSeries 0 (monExp β i - 0) else 0) = 0
              rw [if_pos (Nat.zero_le _), Nat.sub_zero]
              cases hbi : monExp β i with
              | zero => exact False.elim (hne0 hbi)
              | succ d => rfl
            rw [hpb0, infCoeff_zero]
        have hne1 : trim (monMul (monVar (j - 1)) (monVar (k - 1))) ≠ [] := by
          rw [trim_monMul]; intro h0; have := congrArg listSum h0
          rw [listSum_monMul, listSum_monVar, listSum_monVar] at this
          simp only [listSum] at this; omega
        have hne2 : trim (monVar (j + k - 1)) ≠ [] := by
          rw [trim_monVar]; intro h0; have := congrArg listSum h0
          rw [listSum_monVar] at this; simp only [listSum] at this; omega
        intro β
        rw [sOp_congr rfl (polyEq_trans (sOp_congr rfl h1) (sOp_monVar_const (k - 1))) β,
            rawCoeff_polyAdd, rawCoeff_polySmul,
            sOp_congr rfl h1 β, sOp_congr rfl h1 β,
            hconst_zero _ hne1 β, hconst_zero _ hne2 β]
        rfl
    | succ n ih =>
        intro α hsum
        have hex : ∃ i, 1 ≤ monExp α i := by
          clear ih
          induction α with
          | nil => simp only [listSum] at hsum; omega
          | cons a l ihl =>
              simp only [listSum] at hsum
              by_cases ha : a = 0
              · rcases ihl (by omega) with ⟨i, hi⟩
                exact ⟨i + 1, by rw [monExp_cons_succ]; exact hi⟩
              · exact ⟨0, by change 1 ≤ a; omega⟩
        rcases hex with ⟨i, hi⟩
        let α' := monDec α i
        have hmul : trim α = monMul (monVar i) α' := by
          rw [← trim_monMul]
          refine (trim_eq_iff α (monMul (monVar i) α')).2 (fun t => ?_)
          rw [monExp_monMul, monExp_monVar, monExp_monDec]
          by_cases hti : t = i
          · subst hti; rw [if_pos rfl, if_pos rfl]; omega
          · rw [if_neg hti, if_neg hti]; omega
        have hsum' : listSum α' = n := by
          have h1 : listSum (monMul (monVar i) α') = listSum (monVar i) + listSum α' := listSum_monMul _ _
          rw [← hmul, listSum_trim, listSum_monVar] at h1
          omega
        have hpeq : PolyEq [(α, 1)] (polyMul (polyVar i) [(α', 1)]) := by
          intro β
          unfold polyVar
          rw [rawCoeff_single, rawCoeff_polyMul_single_left]
          simp only [List.map_cons, List.map_nil, rawCoeff_single, Int.one_mul, trim_monMul, hmul]
        have hvar : PolyEq (sOp (monVar (j - 1)) (sOp (monVar (k - 1)) (polyVar i)))
            (polyAdd (sOp (monMul (monVar (j - 1)) (monVar (k - 1))) (polyVar i))
              (polySmul (k + 1 : Int) (sOp (monVar (j + k - 1)) (polyVar i)))) := by
          intro β
          rw [sOp_congr rfl (sOp_monVar_polyVar i k hk) β,
              sOp_monVar_monPowVar j i (k + 1) hj (by omega) β,
              rawCoeff_polyAdd, rawCoeff_polySmul,
              sOp_ge_two_polyVar i (monMul (monVar (j - 1)) (monVar (k - 1)))
                (by rw [listSum_monMul, listSum_monVar, listSum_monVar]; omega) β,
              sOp_monVar_polyVar i (j + k) (by omega) β]
          have h0 : rawCoeff polyZero β = 0 := rfl
          rw [h0, Int.zero_add, rawCoeff_single, rawCoeff_single]
          have hdeg : k + 1 + j = j + k + 1 := by omega
          rw [hdeg]
          by_cases h : trim (monPowVar i (j + k + 1)) = trim β
          · rw [if_pos h, if_pos h, Int.mul_one]; omega
          · rw [if_neg h, if_neg h, Int.mul_zero]
        let A : RawPoly := polyVar i
        let B : RawPoly := [(α', 1)]
        let sj := sOp (monVar (j - 1))
        let sk := sOp (monVar (k - 1))
        let sjk := sOp (monMul (monVar (j - 1)) (monVar (k - 1)))
        let ssum := sOp (monVar (j + k - 1))
        have hlhs : PolyEq (sj (sk [(α, 1)]))
            (polyAdd
              (polyAdd (polyMul A (sj (sk B))) (polyMul (sj A) (sk B)))
              (polyAdd (polyMul (sk A) (sj B)) (polyMul (sj (sk A)) B))) := by
          refine polyEq_trans (sOp_congr rfl (polyEq_trans (sOp_congr rfl hpeq) (sOp_leibniz (k - 1) A B))) ?_
          refine polyEq_trans (sOp_add (monVar (j - 1)) _ _) ?_
          exact polyAdd_congr (sOp_leibniz (j - 1) A (sk B)) (sOp_leibniz (j - 1) (sk A) B)
        have hrhs : PolyEq (polyAdd (sjk [(α, 1)]) (polySmul (k + 1 : Int) (ssum [(α, 1)])))
            (polyAdd
              (polyAdd (polyMul A (sjk B))
                (polyAdd (polyMul (sk A) (sj B))
                  (polyAdd (polyMul (sj A) (sk B)) (polyMul (sjk A) B))))
              (polySmul (k + 1 : Int) (polyAdd (polyMul A (ssum B)) (polyMul (ssum A) B)))) := by
          exact polyAdd_congr
            (polyEq_trans (sOp_congr rfl hpeq) (sOp_monMul_twoVars_mul hne' A B))
            (polySmul_congr (k + 1 : Int) (polyEq_trans (sOp_congr rfl hpeq) (sOp_leibniz (j + k - 1) A B)))
        have hihB := ih α' hsum'
        intro β
        rw [hlhs β, hrhs β]
        have hmulA : rawCoeff (polyMul A (sj (sk B))) β =
            rawCoeff (polyMul A (sjk B)) β + (k + 1 : Int) * rawCoeff (polyMul A (ssum B)) β := by
          rw [polyMul_congr (polyEq_refl A) hihB β, rawCoeff_polyMul_splitPairs]
          rw [rawCoeff_polyMul_splitPairs, rawCoeff_polyMul_splitPairs,
              listSumR_mul_left, List.map_map, ← listSumR_map_add]
          refine listSumR_congr _ _ _ (fun p _ => ?_)
          simp only [Function.comp_def, rawCoeff_polyAdd, rawCoeff_polySmul]
          rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (rawCoeff A p.1) (k + 1 : Int), Int.mul_assoc]
        have hmulB : rawCoeff (polyMul (sj (sk A)) B) β =
            rawCoeff (polyMul (sjk A) B) β + (k + 1 : Int) * rawCoeff (polyMul (ssum A) B) β := by
          rw [polyMul_congr hvar (polyEq_refl B) β, rawCoeff_polyMul_splitPairs]
          rw [rawCoeff_polyMul_splitPairs, rawCoeff_polyMul_splitPairs,
              listSumR_mul_left, List.map_map, ← listSumR_map_add]
          refine listSumR_congr _ _ _ (fun p _ => ?_)
          simp only [Function.comp_def, rawCoeff_polyAdd, rawCoeff_polySmul]
          rw [Int.add_mul, Int.mul_assoc]
        simp only [rawCoeff_polyAdd, rawCoeff_polySmul]
        rw [hmulA, hmulB, Int.mul_add (k + 1 : Int)]
        omega
  induction P with
  | nil =>
      intro β
      simp only [rawCoeff_polyAdd, rawCoeff_polySmul]
      rfl
  | cons p rest ih =>
      have hP : (p :: rest : RawPoly) = polyAdd (polySmul p.2 [(p.1, 1)]) rest := by
        simp only [polySmul, List.map_cons, List.map_nil, Int.mul_one, polyAdd, List.cons_append, List.nil_append]
      rw [hP]
      intro β
      rw [sOp_congr rfl (sOp_add (monVar (k - 1)) _ _) β,
          sOp_add (monVar (j - 1)) _ _ β,
          rawCoeff_polyAdd,
          sOp_congr rfl (sOp_smul (monVar (k - 1)) p.2 [(p.1, 1)]) β,
          sOp_smul (monVar (j - 1)) p.2 _ β,
          rawCoeff_polySmul,
          hmon (listSum p.1) p.1 rfl β, ih β,
          rawCoeff_polyAdd, rawCoeff_polyAdd, rawCoeff_polyAdd,
          rawCoeff_polySmul, rawCoeff_polySmul, rawCoeff_polySmul,
          sOp_add (monMul (monVar (j - 1)) (monVar (k - 1))) _ _ β,
          sOp_add (monVar (j + k - 1)) _ _ β,
          rawCoeff_polyAdd, rawCoeff_polyAdd,
          sOp_smul (monMul (monVar (j - 1)) (monVar (k - 1))) p.2 [(p.1, 1)] β,
          sOp_smul (monVar (j + k - 1)) p.2 [(p.1, 1)] β,
          rawCoeff_polySmul, rawCoeff_polySmul]
      have hlin : ∀ (a b c d e f : Int),
          a * (b + c * d) + (e + c * f) = (a * b + e) + c * (a * d + f) := by
        intro a b c d e f
        rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
        omega
      exact hlin p.2 _ (k + 1 : Int) _ _ _

-- Witt Lie bracket: [s_{e_j}, s_{e_k}] = (k - j) s_{e_{j+k}}
private theorem sOp_witt_bracket (j k : Nat) (P : RawPoly) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    PolyEq
      (polyAdd (sOp (monVar (j - 1)) (sOp (monVar (k - 1)) P))
        (polyNeg (sOp (monVar (k - 1)) (sOp (monVar (j - 1)) P))))
      (polySmul ((k : Int) - (j : Int)) (sOp (monVar (j + k - 1)) P)) := by
  intro β
  rw [rawCoeff_polyAdd, rawCoeff_polyNeg, rawCoeff_polySmul]
  by_cases hjk : j = k
  · subst hjk; omega
  · rw [sOp_quad_diff j k P hj hk hjk β, sOp_quad_diff k j P hk hj (fun h => hjk h.symm) β,
        rawCoeff_polyAdd, rawCoeff_polyAdd, rawCoeff_polySmul, rawCoeff_polySmul]
    have hcomm : monMul (monVar (k - 1)) (monVar (j - 1)) = monMul (monVar (j - 1)) (monVar (k - 1)) :=
      monMul_comm _ _
    have hadd : k + j - 1 = j + k - 1 := by omega
    rw [hcomm, hadd]
    have hlin : ∀ (a b : Int),
        (a + ((k : Int) + 1) * b) + -(a + ((j : Int) + 1) * b) = ((k : Int) - (j : Int)) * b := by
      intro a b
      rw [Int.sub_mul, Int.add_mul, Int.add_mul, Int.one_mul]
      omega
    exact hlin _ _

-- Non-degeneracy witness: [s_{e_1}, s_{e_2}](x_0) = x_0^4 != 0
private theorem sOp_nondegen_witness :
    rawCoeff
      (polyAdd (sOp (monVar 0) (sOp (monVar 1) (polyVar 0)))
        (polyNeg (sOp (monVar 1) (sOp (monVar 0) (polyVar 0)))))
      (monPowVar 0 4) = 1 := by
  have h1 := sOp_witt_bracket 1 2 (polyVar 0) (by omega) (by omega) (monPowVar 0 4)
  change rawCoeff
    (polyAdd (sOp (monVar 0) (sOp (monVar 1) (polyVar 0)))
      (polyNeg (sOp (monVar 1) (sOp (monVar 0) (polyVar 0)))))
    (monPowVar 0 4) =
    rawCoeff (polySmul ((2 : Int) - (1 : Int)) (sOp (monVar 2) (polyVar 0))) (monPowVar 0 4) at h1
  rw [h1, rawCoeff_polySmul, sOp_monVar_polyVar 0 3 (by omega) (monPowVar 0 4), rawCoeff_single]
  rw [if_pos rfl]
  rfl

-- ============================================================================
-- Faithfulness: {s_omega} is Z-linearly independent in End_Z(Z[x_0, x_1, ...])
-- ============================================================================

private def targetBetaAux : Nat → List Nat → List Nat
  | _, [] => []
  | k, a :: l => List.replicate a (k + 1) ++ targetBetaAux (k + 1) l

private def targetBeta (ω : List Nat) : List Nat :=
  targetBetaAux 1 ω

private theorem targetBetaAux_length (k : Nat) (ω : List Nat) :
    (targetBetaAux k ω).length = listSum ω := by
  induction ω generalizing k with
  | nil => rfl
  | cons a l ih =>
      simp only [targetBetaAux, List.length_append, List.length_replicate, listSum, ih]

private theorem monPullbackCoeff_replicate_append (β₁ β₂ : List Nat) :
    monPullbackCoeff uSeries (List.replicate (β₁.length + β₂.length) 1) (β₁ ++ β₂) =
      monPullbackCoeff uSeries (List.replicate β₁.length 1) β₁ *
      monPullbackCoeff uSeries (List.replicate β₂.length 1) β₂ := by
  unfold monPullbackCoeff
  rw [List.length_replicate, List.length_replicate, List.length_replicate, List.length_append,
      Nat.max_self, Nat.max_self, Nat.max_self, finProd_add]
  congr 1
  · refine finProd_congr (fun i hi => ?_)
    have h1 : monExp (List.replicate (β₁.length + β₂.length) 1) i = 1 := by
      unfold monExp; rw [List.getD_eq_getElem?_getD]
      have hlt : i < (List.replicate (β₁.length + β₂.length) 1).length := by rw [List.length_replicate]; omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_replicate]
    have h2 : monExp (List.replicate β₁.length 1) i = 1 := by
      unfold monExp; rw [List.getD_eq_getElem?_getD]
      have hlt : i < (List.replicate β₁.length 1).length := by rw [List.length_replicate]; omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_replicate]
    have h3 : monExp (β₁ ++ β₂) i = monExp β₁ i := by
      unfold monExp; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hi]
    rw [h1, h2, h3]
  · refine finProd_congr (fun i hi => ?_)
    have h1 : monExp (List.replicate (β₁.length + β₂.length) 1) (β₁.length + i) = 1 := by
      unfold monExp; rw [List.getD_eq_getElem?_getD]
      have hlt : β₁.length + i < (List.replicate (β₁.length + β₂.length) 1).length := by
        rw [List.length_replicate]; omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_replicate]
    have h2 : monExp (List.replicate β₂.length 1) i = 1 := by
      unfold monExp; rw [List.getD_eq_getElem?_getD]
      have hlt : i < (List.replicate β₂.length 1).length := by rw [List.length_replicate]; omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_replicate]
    have h3 : monExp (β₁ ++ β₂) (β₁.length + i) = monExp β₂ i := by
      unfold monExp; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [h1, h2, h3]

private theorem monPullbackCoeff_replicate_const (a k : Nat) (hk : 1 ≤ k) :
    monPullbackCoeff uSeries (List.replicate a 1) (List.replicate a (k + 1)) =
      infMk [(monPowVar (k - 1) a, 1)] := by
  induction a with
  | zero =>
      unfold monPullbackCoeff monPowVar
      simp only [List.length_replicate, Nat.max_self, finProd]
      rfl
  | succ a ih =>
      rw [replicate_succ_eq_append a (k + 1)]
      have hlen1 : (List.replicate a (k + 1)).length = a := List.length_replicate
      have hlen2 : ([k + 1] : List Nat).length = 1 := rfl
      have hlen : a + 1 = (List.replicate a (k + 1)).length + ([k + 1] : List Nat).length := by
        rw [hlen1, hlen2]
      rw [hlen, monPullbackCoeff_replicate_append, hlen1, hlen2, ih]
      have hone : monPullbackCoeff uSeries (List.replicate 1 1) [k + 1] = infMk [(monVar (k - 1), 1)] := by
        unfold monPullbackCoeff
        simp only [List.length_replicate, List.length_singleton, Nat.max_self, finProd, one_mul]
        change (if 1 ≤ k + 1 then powCoeff uSeries 1 ((k + 1) - 1) else 0) = infMk [(monVar (k - 1), 1)]
        rw [if_pos (by omega), Nat.add_sub_cancel]
        have hpow1 : powCoeff uSeries 1 k = uSeries k := by
          simp only [powCoeff]
          rw [finSum_eq_single (Nat.zero_lt_succ k)]
          · simp only [powCoeff, one_mul, Nat.sub_zero]
          · intro j _ hne
            cases j with
            | zero => exact False.elim (hne rfl)
            | succ j => simp only [powCoeff, zero_mul]
        rw [hpow1]
        cases hk' : k with
        | zero => omega
        | succ m => rfl
      rw [hone, infMk_single_mul, Int.mul_one]
      have hmon : monMul (monPowVar (k - 1) a) (monVar (k - 1)) = monPowVar (k - 1) (a + 1) := by
        rw [← trim_monMul, ← trim_monPowVar (k - 1) (a + 1)]
        refine (trim_eq_iff _ _).2 (fun t => ?_)
        rw [monExp_monMul, monExp_monPowVar, monExp_monVar, monExp_monPowVar]
        by_cases ht : t = k - 1
        · subst ht; rw [if_pos rfl, if_pos rfl, if_pos rfl]
        · rw [if_neg ht, if_neg ht, if_neg ht]
      rw [hmon]

private theorem monPullbackCoeff_targetBetaAux (k : Nat) (hk : 1 ≤ k) (ω : List Nat) :
    monPullbackCoeff uSeries (List.replicate (listSum ω) 1) (targetBetaAux k ω) =
      infMk [(List.replicate (k - 1) 0 ++ ω, 1)] := by
  induction ω generalizing k with
  | nil =>
      simp only [listSum, targetBetaAux]
      apply infPoly_ext
      intro m
      change infCoeff (1 : InfPoly) m = _
      rw [infCoeff_one, infCoeff_mk_single, List.append_nil, trim_replicate_zero]
      by_cases h : trim m = []
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  | cons a l ih =>
      simp only [listSum, targetBetaAux]
      have hlen1 : (List.replicate a (k + 1)).length = a := List.length_replicate
      have hlen2 : (targetBetaAux (k + 1) l).length = listSum l := targetBetaAux_length (k + 1) l
      have hlen : a + listSum l = (List.replicate a (k + 1)).length + (targetBetaAux (k + 1) l).length := by
        rw [hlen1, hlen2]
      rw [hlen, monPullbackCoeff_replicate_append, hlen1, hlen2,
          monPullbackCoeff_replicate_const a k hk, ih (k + 1) (by omega), infMk_single_mul, Int.mul_one]
      apply infPoly_ext
      intro m
      rw [infCoeff_mk_single, infCoeff_mk_single]
      have htr : trim (monMul (monPowVar (k - 1) a) (List.replicate (k + 1 - 1) 0 ++ l)) =
          trim (List.replicate (k - 1) 0 ++ a :: l) := by
        refine (trim_eq_iff _ _).2 (fun t => ?_)
        rw [monExp_monMul, monExp_monPowVar]
        have h1 : monExp (List.replicate (k + 1 - 1) 0 ++ l) t =
            if t < k then 0 else monExp l (t - k) := by
          unfold monExp; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          have hk1 : k + 1 - 1 = k := by omega
          rw [hk1]
          by_cases hlt : t < k
          · rw [if_pos hlt]
            have h1' : t < (List.replicate k 0).length := by rw [List.length_replicate]; exact hlt
            rw [List.getElem?_append_left h1', List.getElem?_eq_getElem h1', Option.getD_some,
                List.getElem_replicate]
          · rw [if_neg hlt, List.getElem?_append_right (by rw [List.length_replicate]; omega),
                List.length_replicate]
        have h2 : monExp (List.replicate (k - 1) 0 ++ a :: l) t =
            if t < k - 1 then 0 else if t = k - 1 then a else monExp l (t - k) := by
          unfold monExp; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          by_cases hlt : t < k - 1
          · rw [if_pos hlt]
            have h1' : t < (List.replicate (k - 1) 0).length := by rw [List.length_replicate]; exact hlt
            rw [List.getElem?_append_left h1', List.getElem?_eq_getElem h1', Option.getD_some,
                List.getElem_replicate]
          · rw [if_neg hlt, List.getElem?_append_right (by rw [List.length_replicate]; omega),
                List.length_replicate]
            by_cases heq : t = k - 1
            · rw [if_pos heq, heq, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            · rw [if_neg heq]
              have hsub : t - (k - 1) = (t - k) + 1 := by omega
              rw [hsub, List.getElem?_cons_succ]
        rw [h1, h2]
        by_cases hlt : t < k - 1
        · rw [if_pos hlt, if_neg (by omega), if_pos (by omega)]
        · by_cases heq : t = k - 1
          · rw [if_neg hlt, if_pos heq, if_pos heq, if_pos (by omega), Nat.add_zero]
          · rw [if_neg hlt, if_neg heq, if_neg heq, if_neg (by omega), Nat.zero_add]
      rw [htr]

private theorem sOp_faithful (L : List (List Nat × Int))
    (hnd : (L.map (fun p => trim p.1)).Nodup)
    (hzero : ∀ P, PolyEq
      (L.foldr (fun p acc => polyAdd (polySmul p.2 (sOp p.1 P)) acc) polyZero) polyZero) :
    ∀ p ∈ L, p.2 = 0 := by
  intro p hp
  let P : RawPoly := [(List.replicate (listSum p.1) 1, 1)]
  let β : List Nat := targetBeta p.1
  have hev := hzero P β
  rw [rawCoeff_foldr_add] at hev
  change listSumR (L.map (fun q => rawCoeff (polySmul q.2 (sOp q.1 P)) β)) = 0 at hev
  have hterm : ∀ q : List Nat × Int,
      rawCoeff (polySmul q.2 (sOp q.1 P)) β = if trim p.1 = trim q.1 then q.2 else 0 := by
    intro q
    rw [rawCoeff_polySmul, rawCoeff_sOp]
    have hpb : polyPullbackCoeff uSeries P β = infMk [(p.1, 1)] := by
      change ((1 : Int) : InfPoly) * monPullbackCoeff uSeries (List.replicate (listSum p.1) 1) (targetBetaAux 1 p.1) + 0 = _
      rw [intCast_one_eq, one_mul, add_zero, monPullbackCoeff_targetBetaAux 1 (by omega) p.1]
      rfl
    rw [hpb, infCoeff_mk_single]
    by_cases h : trim p.1 = trim q.1
    · rw [if_pos h, if_pos h, Int.mul_one]
    · rw [if_neg h, if_neg h, Int.mul_zero]
  rw [listSumR_congr _ _ _ (fun q _ => hterm q)] at hev
  have hsingle : ∀ (l : List (List Nat × Int)), (l.map (fun q => trim q.1)).Nodup →
      ∀ r ∈ l, listSumR (l.map (fun q => if trim r.1 = trim q.1 then q.2 else 0)) = r.2 := by
    intro l
    induction l with
    | nil => intro _ r hr; exact False.elim (List.not_mem_nil hr)
    | cons a l ih =>
        intro hl r hr
        simp only [List.map_cons] at hl
        cases hl with
        | cons ha hl' =>
            simp only [List.map_cons, listSumR]
            cases hr with
            | head =>
                rw [if_pos rfl]
                have hrest : listSumR (l.map (fun q => if trim a.1 = trim q.1 then q.2 else 0)) = 0 := by
                  refine listSumR_zero l _ (fun q hq => ?_)
                  have hne : trim a.1 ≠ trim q.1 :=
                    ha (trim q.1) (List.mem_map.2 ⟨q, hq, rfl⟩)
                  rw [if_neg hne]
                rw [hrest, Int.add_zero]
            | tail _ hr' =>
                have hne : trim r.1 ≠ trim a.1 := fun h =>
                  ha (trim r.1) (List.mem_map.2 ⟨r, hr', rfl⟩) h.symm
                rw [if_neg hne, Int.zero_add]
                exact ih hl' r hr'
  rw [hsingle L hnd p hp] at hev
  exact hev

end LandweberNovikov

-- ============================================================================
-- Section 5: Final Assembly of OMA.solution
-- ============================================================================

private theorem main_proof :
    (∀ (R : Type) [CommRing R],
      strictId R 0 = 1 ∧
      (∀ f g : Nat → R, f 0 = 1 → g 0 = 1 → strictComp f g 0 = 1) ∧
      (∀ f : Nat → R, f 0 = 1 → strictComp (strictId R) f = f ∧ strictComp f (strictId R) = f) ∧
      (∀ f g h : Nat → R, f 0 = 1 → g 0 = 1 → h 0 = 1 →
        strictComp (strictComp f g) h = strictComp f (strictComp g h)) ∧
      (∀ f : Nat → R, f 0 = 1 →
        ∃ g : Nat → R, g 0 = 1 ∧ strictComp f g = strictId R ∧ strictComp g f = strictId R)) ∧
    (∀ (R : Type) [CommRing R] (f g : Nat → R), f 0 = 1 → g 0 = 1 →
      (∀ P β, polyPullbackCoeff (strictId R) P β = (rawCoeff P β : R)) ∧
      (∀ i k, polyPullbackCoeff f (polyVar i) (monPowVar i (k + 1)) = f k) ∧
      (∀ a d, powCoeff (strictComp f g) a d =
        finSum (d + 1) (fun c => powCoeff f a c * powCoeff g (a + c) (d - c))) ∧
      (∀ α₁ α₂ β, monPullbackCoeff f (monMul α₁ α₂) β =
        listSumR ((splitPairs β).map (fun p =>
          monPullbackCoeff f α₁ p.1 * monPullbackCoeff f α₂ p.2)))) ∧
    (∃ sOp : List Nat → RawPoly → RawPoly,
      (∀ ω₁ ω₂ P Q, trim ω₁ = trim ω₂ → PolyEq P Q → PolyEq (sOp ω₁ P) (sOp ω₂ Q)) ∧
      (∀ ω P Q, PolyEq (sOp ω (polyAdd P Q)) (polyAdd (sOp ω P) (sOp ω Q))) ∧
      (∀ ω c P, PolyEq (sOp ω (polySmul c P)) (polySmul c (sOp ω P))) ∧
      (∀ (R : Type) [CommRing R] (f : Nat → R), f 0 = 1 →
        ∀ P β, polyPullbackCoeff f P β =
          listSumR ((boundedSeqs (listSum β) (listSum β)).map (fun ω =>
            (rawCoeff (sOp ω P) β : R) * evalMon f ω))) ∧
      (∀ sOp' : List Nat → RawPoly → RawPoly,
        (∀ ω₁ ω₂ P, trim ω₁ = trim ω₂ → PolyEq (sOp' ω₁ P) (sOp' ω₂ P)) →
        (∀ ω P β, listSum β < omegaWeight ω → rawCoeff (sOp' ω P) β = 0) →
        (∀ (R : Type) [CommRing R] (f : Nat → R), f 0 = 1 →
          ∀ P β, polyPullbackCoeff f P β =
            listSumR ((boundedSeqs (listSum β) (listSum β)).map (fun ω =>
              (rawCoeff (sOp' ω P) β : R) * evalMon f ω))) →
        ∀ ω P, PolyEq (sOp' ω P) (sOp ω P)) ∧
      (∀ P, PolyEq (sOp [] P) P) ∧
      (∀ ω P Q, PolyEq (sOp ω (polyMul P Q))
        ((splitPairs ω).foldr
          (fun p acc => polyAdd (polyMul (sOp p.1 P) (sOp p.2 Q)) acc) polyZero)) ∧
      (∀ k P, 1 ≤ k → PolyEq (sOp (monVar (k - 1)) P) (wittDiff k P)) ∧
      (∀ i k, 1 ≤ k → PolyEq (sOp (monVar (k - 1)) (polyVar i)) [(monPowVar i (k + 1), 1)]) ∧
      (∀ i ω, 2 ≤ listSum ω → PolyEq (sOp ω (polyVar i)) polyZero) ∧
      (∀ j P, 1 ≤ j →
        PolyEq (sOp (monVar (j - 1)) (sOp (monVar (j - 1)) P))
          (polyAdd (polySmul 2 (sOp (monPowVar (j - 1) 2) P))
            (polySmul (j + 1 : Int) (sOp (monVar (2 * j - 1)) P)))) ∧
      (∀ j k P, 1 ≤ j → 1 ≤ k → j ≠ k →
        PolyEq (sOp (monVar (j - 1)) (sOp (monVar (k - 1)) P))
          (polyAdd (sOp (monMul (monVar (j - 1)) (monVar (k - 1))) P)
            (polySmul (k + 1 : Int) (sOp (monVar (j + k - 1)) P)))) ∧
      (∀ j k P, 1 ≤ j → 1 ≤ k →
        PolyEq
          (polyAdd (sOp (monVar (j - 1)) (sOp (monVar (k - 1)) P))
            (polyNeg (sOp (monVar (k - 1)) (sOp (monVar (j - 1)) P))))
          (polySmul ((k : Int) - (j : Int)) (sOp (monVar (j + k - 1)) P))) ∧
      (rawCoeff
        (polyAdd (sOp (monVar 0) (sOp (monVar 1) (polyVar 0)))
          (polyNeg (sOp (monVar 1) (sOp (monVar 0) (polyVar 0)))))
        (monPowVar 0 4) = 1) ∧
      (∀ L : List (List Nat × Int),
        (L.map (fun p => trim p.1)).Nodup →
        (∀ P, PolyEq
          (L.foldr (fun p acc => polyAdd (polySmul p.2 (sOp p.1 P)) acc) polyZero) polyZero) →
        ∀ p ∈ L, p.2 = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _
    exact ⟨if_pos rfl,
           fun f g hf hg => strictComp_zero hf hg,
           fun f _ => ⟨strictComp_id_left, strictComp_id_right⟩,
           fun f g h _ _ _ => strictComp_assoc f g h,
           fun f hf => strictComp_inv_exists hf⟩
  · intro R _ f g _ _
    exact ⟨fun P β => polyPullbackCoeff_strictId P β,
           fun i k => polyPullbackCoeff_polyVar f i k,
           fun a d => powCoeff_strictComp f g a d,
           fun α₁ α₂ β => monPullbackCoeff_monMul f α₁ α₂ β⟩
  · exact ⟨sOp,
           fun _ _ _ _ hω hP => sOp_congr hω hP,
           fun ω P Q => sOp_add ω P Q,
           fun ω c P => sOp_smul ω c P,
           fun _ _ _ hf P β => sOp_bridge hf P β,
           fun sOp' h1 h2 h3 => sOp_unique sOp' h1 h2 h3,
           fun P => sOp_nil P,
           fun ω P Q => sOp_cartan ω P Q,
           fun k P hk => sOp_monVar_eq_wittDiff k P hk,
           fun i k hk => sOp_monVar_polyVar i k hk,
           fun i ω hω => sOp_ge_two_polyVar i ω hω,
           fun j P hj => sOp_quad_same j P hj,
           fun j k P hj hk hne => sOp_quad_diff j k P hj hk hne,
           fun j k P hj hk => sOp_witt_bracket j k P hj hk,
           sOp_nondegen_witness,
           fun L hnd hzero => sOp_faithful L hnd hzero⟩

end OMA.P_mo_155947

theorem OMA.solution : type_of% @OMA.S_mo_155947.main :=
  OMA.P_mo_155947.main_proof
