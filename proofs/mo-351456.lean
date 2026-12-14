import OMAStatements.S_mo_351456

namespace OMA.S_mo_351456

/-! ### Elementary `CommRing` helper lemmas (zero extra imports) -/

private theorem add_left_cancel' {R : Type} [CommRing R] {a b c : R}
    (h : c + a = c + b) : a = b :=
  calc a = 0 + a := (zero_add a).symm
    _ = (-c + c) + a := by rw [neg_add_cancel]
    _ = -c + (c + a) := add_assoc (-c) c a
    _ = -c + (c + b) := by rw [h]
    _ = (-c + c) + b := (add_assoc (-c) c b).symm
    _ = 0 + b := by rw [neg_add_cancel]
    _ = b := zero_add b

private theorem neg_eq_of_add_eq_zero' {R : Type} [CommRing R] {a b : R}
    (h : a + b = 0) : -a = b :=
  add_left_cancel' (c := a) (by rw [add_neg_cancel, h])

private theorem neg_neg' {R : Type} [CommRing R] (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero' (neg_add_cancel a)

private theorem neg_mul' {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← right_distrib, add_neg_cancel, zero_mul]
  exact (neg_eq_of_add_eq_zero' h).symm

private theorem mul_neg' {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul', mul_comm]

private theorem mul_sub' {R : Type} [CommRing R] (a b c : R) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg', ← sub_eq_add_neg]

private theorem sub_mul' {R : Type} [CommRing R] (a b c : R) :
    (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul', ← sub_eq_add_neg]

private theorem sub_self' {R : Type} [CommRing R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private theorem sub_zero' {R : Type} [CommRing R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg]
  have h0 : -(0 : R) = 0 := neg_eq_of_add_eq_zero' (add_zero 0)
  rw [h0, add_zero]

private theorem sub_eq_zero_imp_eq {R : Type} [CommRing R] {a b : R} (h : a - b = 0) : a = b :=
  calc a = (a - b) + b := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

private theorem two_eq_one_add_one {R : Type} [CommRing R] : (2 : R) = 1 + 1 :=
  one_add_one_eq_two.symm

/-! ### Part 1: Exact `SL_3` Coset Decompositions -/

private theorem mat3_ext {R : Type} {A B : Mat3 R}
    (h : ∀ i j : Fin 3, A i j = B i j) : A = B :=
  funext fun i => funext fun j => h i j

private theorem forall_fin3 {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private theorem part1 :
    ∀ (R : Type) [CommRing R] (a b c : R),
      mat3Mul (u1Mat b (c - a * b)) (p1Mat a) = u12Mat a b c ∧
      mat3Mul (u2Mat a c) (p2Mat b) = u12Mat a b c ∧
      (∀ (b' y' : R) (P : Mat3 R),
        P ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 →
        P ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 →
        P ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 →
        P ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 →
        P ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 →
        P ⟨2, by decide⟩ ⟨0, by decide⟩ = 0 →
        P ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 →
        P ⟨2, by decide⟩ ⟨2, by decide⟩ = 1 →
        mat3Mul (u1Mat b' y') P = u12Mat a b c →
        b' = b ∧ y' = c - a * b) ∧
      (∀ (a' c' : R) (P : Mat3 R),
        P ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 →
        P ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 →
        P ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 →
        P ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 →
        P ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 →
        P ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 →
        P ⟨2, by decide⟩ ⟨0, by decide⟩ = 0 →
        P ⟨2, by decide⟩ ⟨2, by decide⟩ = 1 →
        mat3Mul (u2Mat a' c') P = u12Mat a b c →
        a' = a ∧ c' = c) := by
  intro R _ a b c
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mat3_ext; apply forall_fin3 <;> apply forall_fin3 <;>
    (dsimp only [mat3Mul, u1Mat, p1Mat, u12Mat];
     simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero])
    rw [sub_eq_add_neg, add_assoc, mul_comm b a, neg_add_cancel, add_zero]
  · apply mat3_ext; apply forall_fin3 <;> apply forall_fin3 <;>
    (dsimp only [mat3Mul, u2Mat, p2Mat, u12Mat];
     simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero])
  · intro b' y' P h00 h01 h02 h11 h12 h20 h21 h22 heq
    have h10 : P ⟨1, by decide⟩ ⟨0, by decide⟩ = a := by
      have h := congrFun (congrFun heq ⟨1, by decide⟩) ⟨0, by decide⟩
      dsimp only [mat3Mul, u1Mat, u12Mat] at h
      simp only [zero_mul, one_mul, zero_add, add_zero] at h
      exact h
    have hb : b' = b := by
      have h := congrFun (congrFun heq ⟨2, by decide⟩) ⟨1, by decide⟩
      dsimp only [mat3Mul, u1Mat, u12Mat] at h
      rw [h01, h11, h21] at h
      simp only [mul_zero, mul_one, zero_add, add_zero] at h
      exact h
    have hy : y' = c - a * b := by
      have h := congrFun (congrFun heq ⟨2, by decide⟩) ⟨0, by decide⟩
      dsimp only [mat3Mul, u1Mat, u12Mat] at h
      rw [h00, h10, h20, hb] at h
      simp only [mul_one, mul_zero, add_zero] at h
      calc y' = (y' + b * a) + -(a * b) := by
                rw [mul_comm b a, add_assoc, add_neg_cancel, add_zero]
        _ = c + -(a * b) := by rw [h]
        _ = c - a * b := (sub_eq_add_neg c (a * b)).symm
    exact ⟨hb, hy⟩
  · intro a' c' P h00 h01 h02 h10 h11 h12 h20 h22 heq
    have ha : a' = a := by
      have h := congrFun (congrFun heq ⟨1, by decide⟩) ⟨0, by decide⟩
      dsimp only [mat3Mul, u2Mat, u12Mat] at h
      rw [h00, h10, h20] at h
      simp only [mul_one, mul_zero, add_zero] at h
      exact h
    have hc : c' = c := by
      have h := congrFun (congrFun heq ⟨2, by decide⟩) ⟨0, by decide⟩
      dsimp only [mat3Mul, u2Mat, u12Mat] at h
      rw [h00, h10, h20] at h
      simp only [mul_one, mul_zero, add_zero] at h
      exact h
    exact ⟨ha, hc⟩

/-! ### Part 2: Uniform Scheme-Level Connectedness `H̃₀(V_*(R); ℤ) = 0` -/

private def scaleChain {E : Type} (n : Int) : List (Int × E) → List (Int × E)
  | [] => []
  | (c, e) :: rest => (n * c, e) :: scaleChain n rest

private theorem bdry1_append {R : Type} [CommRing R] [DecidableEq R]
    (ch₁ ch₂ : List (Int × (R × R × R))) (v : Vertex R) :
    bdry1 (ch₁ ++ ch₂) v = bdry1 ch₁ v + bdry1 ch₂ v := by
  induction ch₁ with
  | nil => simp [bdry1]
  | cons p rest ih =>
      rcases p with ⟨c, e⟩
      dsimp only [List.cons_append, bdry1]
      rw [ih]
      omega

private theorem ite_mul_left (p : Prop) [Decidable p] (n c : Int) :
    (if p then n * c else 0) = n * (if p then c else 0) := by
  split <;> simp

private theorem bdry1_scale {R : Type} [CommRing R] [DecidableEq R]
    (n : Int) (ch : List (Int × (R × R × R))) (v : Vertex R) :
    bdry1 (scaleChain n ch) v = n * bdry1 ch v := by
  induction ch with
  | nil => simp [scaleChain, bdry1]
  | cons p rest ih =>
      rcases p with ⟨c, e⟩
      dsimp only [scaleChain, bdry1]
      rw [ih, ite_mul_left, ite_mul_left, ← Int.mul_add, ← Int.mul_sub]

private def pathToOrigin1 {R : Type} [CommRing R] (b y : R) : List (Int × (R × R × R)) :=
  [(1, (0, b, y)), (-1, (0, 0, y)), (1, (1, 0, y)),
   (-1, (1, y, y)), (1, (0, y, 0)), (-1, (0, 0, 0))]

private def pathToOrigin {R : Type} [CommRing R] : Vertex R → List (Int × (R × R × R))
  | Sum.inl (b, y) => pathToOrigin1 b y
  | Sum.inr (a, c) => (-1, (a, 0, c)) :: pathToOrigin1 0 c

private theorem bdry1_cons_pos {R : Type} [CommRing R] [DecidableEq R]
    (e : R × R × R) (rest : List (Int × (R × R × R))) (v : Vertex R) :
    bdry1 ((1, e) :: rest) v =
      bdry1 rest v + (if v = Sum.inl (d1Map e) then 1 else 0) -
        (if v = Sum.inr (d2Map e) then 1 else 0) := rfl

private theorem bdry1_cons_neg {R : Type} [CommRing R] [DecidableEq R]
    (e : R × R × R) (rest : List (Int × (R × R × R))) (v : Vertex R) :
    bdry1 ((-1, e) :: rest) v =
      bdry1 rest v - (if v = Sum.inl (d1Map e) then 1 else 0) +
        (if v = Sum.inr (d2Map e) then 1 else 0) := by
  dsimp only [bdry1]
  split <;> split <;> omega

private theorem cancel_pair (s x y z : Int) :
    s - y + z + x - z = s + x - y := by
  omega

private theorem bdry1_pair {R : Type} [CommRing R] [DecidableEq R]
    (a b₁ b₂ c : R) (rest : List (Int × (R × R × R))) (v : Vertex R) :
    bdry1 ((1, (a, b₁, c)) :: (-1, (a, b₂, c)) :: rest) v =
      bdry1 rest v + (if v = Sum.inl (b₁, c - a * b₁) then 1 else 0) -
        (if v = Sum.inl (b₂, c - a * b₂) then 1 else 0) := by
  rw [bdry1_cons_pos, bdry1_cons_neg]
  dsimp only [d1Map, d2Map]
  exact cancel_pair _ _ _ _

private theorem cancel_3steps (x0 x2 x4 x6 : Int) :
    0 + x4 - x6 + x2 - x4 + x0 - x2 = x0 - x6 := by
  omega

private theorem cancel_step1 (x0 x1 x2 : Int) :
    (x1 - x2) - x1 + x0 = x0 - x2 := by
  omega

private theorem cancel_3cycle (x0 x2 x4 : Int) :
    0 + x4 - x0 + x2 - x4 + x0 - x2 = 0 := by
  omega

private theorem bdry1_pathToOrigin1 {R : Type} [CommRing R] [DecidableEq R]
    (b y : R) (v : Vertex R) :
    bdry1 (pathToOrigin1 b y) v =
      (if v = Sum.inl (b, y) then 1 else 0) - (if v = Sum.inl (0, 0) then 1 else 0) := by
  dsimp only [pathToOrigin1]
  rw [bdry1_pair, bdry1_pair, bdry1_pair]
  dsimp only [bdry1]
  simp only [zero_mul, mul_zero, one_mul, sub_zero', sub_self']
  exact cancel_3steps _ _ _ _

private theorem bdry1_pathToOrigin {R : Type} [CommRing R] [DecidableEq R]
    (x v : Vertex R) :
    bdry1 (pathToOrigin x) v =
      (if v = x then 1 else 0) - (if v = Sum.inl (0, 0) then 1 else 0) := by
  rcases x with ⟨b, y⟩ | ⟨a, c⟩
  · exact bdry1_pathToOrigin1 b y v
  · dsimp only [pathToOrigin]
    rw [bdry1_cons_neg, bdry1_pathToOrigin1]
    dsimp only [d1Map, d2Map]
    simp only [mul_zero, sub_zero']
    exact cancel_step1 _ _ _

private def coneChain {R : Type} [CommRing R] :
    List (Int × Vertex R) → List (Int × (R × R × R))
  | [] => []
  | (n, x) :: rest => scaleChain n (pathToOrigin x) ++ coneChain rest

private theorem bdry1_coneChain {R : Type} [CommRing R] [DecidableEq R]
    (z : List (Int × Vertex R)) (v : Vertex R) :
    bdry1 (coneChain z) v =
      eval0 z v - (if v = Sum.inl (0, 0) then aug0 z else 0) := by
  induction z with
  | nil => simp [coneChain, bdry1, eval0, aug0]
  | cons p rest ih =>
      rcases p with ⟨n, x⟩
      dsimp only [coneChain, eval0, aug0]
      rw [bdry1_append, bdry1_scale, bdry1_pathToOrigin, ih, Int.mul_sub]
      rw [← ite_mul_left, ← ite_mul_left, Int.mul_one]
      by_cases h0 : v = Sum.inl (0, 0)
      · rw [if_pos h0, if_pos h0, if_pos h0]; omega
      · rw [if_neg h0, if_neg h0, if_neg h0]; omega

private theorem part2 :
    ∀ (R : Type) [CommRing R] [DecidableEq R] (z : List (Int × Vertex R)),
      aug0 z = 0 →
      ∃ ch : List (Int × (R × R × R)), ∀ v : Vertex R, bdry1 ch v = eval0 z v := by
  intro R _ _ z haug
  refine ⟨coneChain z, fun v => ?_⟩
  rw [bdry1_coneChain, haug]
  simp

/-! ### Part 3: Girth `≥ 6`, Uniform 6-Cycle in `H₁`, and `𝔽₂` Contrast -/

private theorem part3_no4cycle :
    ∀ (R : Type) [CommRing R],
      (∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) →
      ∀ (a₁ a₂ b₁ b₂ c₁ c₂ y₁ y₂ : R),
        y₁ = c₁ - a₁ * b₁ →
        y₂ = c₁ - a₁ * b₂ →
        y₂ = c₂ - a₂ * b₂ →
        y₁ = c₂ - a₂ * b₁ →
        a₁ = a₂ ∨ b₁ = b₂ := by
  intro R _ hdom a₁ a₂ b₁ b₂ c₁ c₂ y₁ y₂ h1 h2 h3 h4
  have hd1 : a₁ * (b₂ - b₁) = y₁ - y₂ := by
    rw [h1, h2, mul_sub']
    simp only [sub_eq_add_neg]
    have hneg : -(c₁ + -(a₁ * b₂)) = -c₁ + a₁ * b₂ := by
      apply neg_eq_of_add_eq_zero'
      calc (c₁ + -(a₁ * b₂)) + (-c₁ + a₁ * b₂)
          = ((c₁ + -(a₁ * b₂)) + -c₁) + a₁ * b₂ := (add_assoc _ _ _).symm
        _ = ((-(a₁ * b₂) + c₁) + -c₁) + a₁ * b₂ := by rw [add_comm c₁]
        _ = (-(a₁ * b₂) + (c₁ + -c₁)) + a₁ * b₂ := by rw [add_assoc (-(a₁ * b₂)) c₁ (-c₁)]
        _ = (-(a₁ * b₂) + 0) + a₁ * b₂ := by rw [add_neg_cancel]
        _ = -(a₁ * b₂) + a₁ * b₂ := by rw [add_zero]
        _ = 0 := neg_add_cancel _
    rw [hneg]
    calc a₁ * b₂ + -(a₁ * b₁)
        = (0 + a₁ * b₂) + -(a₁ * b₁) := by rw [zero_add]
      _ = ((c₁ + -c₁) + a₁ * b₂) + -(a₁ * b₁) := by rw [add_neg_cancel]
      _ = (c₁ + (-c₁ + a₁ * b₂)) + -(a₁ * b₁) := by rw [add_assoc c₁]
      _ = c₁ + ((-c₁ + a₁ * b₂) + -(a₁ * b₁)) := add_assoc c₁ _ _
      _ = c₁ + (-(a₁ * b₁) + (-c₁ + a₁ * b₂)) := by rw [add_comm (-c₁ + a₁ * b₂)]
      _ = (c₁ + -(a₁ * b₁)) + (-c₁ + a₁ * b₂) := (add_assoc _ _ _).symm
  have hd2 : a₂ * (b₂ - b₁) = y₁ - y₂ := by
    rw [h4, h3, mul_sub']
    simp only [sub_eq_add_neg]
    have hneg : -(c₂ + -(a₂ * b₂)) = -c₂ + a₂ * b₂ := by
      apply neg_eq_of_add_eq_zero'
      calc (c₂ + -(a₂ * b₂)) + (-c₂ + a₂ * b₂)
          = ((c₂ + -(a₂ * b₂)) + -c₂) + a₂ * b₂ := (add_assoc _ _ _).symm
        _ = ((-(a₂ * b₂) + c₂) + -c₂) + a₂ * b₂ := by rw [add_comm c₂]
        _ = (-(a₂ * b₂) + (c₂ + -c₂)) + a₂ * b₂ := by rw [add_assoc (-(a₂ * b₂)) c₂ (-c₂)]
        _ = (-(a₂ * b₂) + 0) + a₂ * b₂ := by rw [add_neg_cancel]
        _ = -(a₂ * b₂) + a₂ * b₂ := by rw [add_zero]
        _ = 0 := neg_add_cancel _
    rw [hneg]
    calc a₂ * b₂ + -(a₂ * b₁)
        = (0 + a₂ * b₂) + -(a₂ * b₁) := by rw [zero_add]
      _ = ((c₂ + -c₂) + a₂ * b₂) + -(a₂ * b₁) := by rw [add_neg_cancel]
      _ = (c₂ + (-c₂ + a₂ * b₂)) + -(a₂ * b₁) := by rw [add_assoc c₂]
      _ = c₂ + ((-c₂ + a₂ * b₂) + -(a₂ * b₁)) := add_assoc c₂ _ _
      _ = c₂ + (-(a₂ * b₁) + (-c₂ + a₂ * b₂)) := by rw [add_comm (-c₂ + a₂ * b₂)]
      _ = (c₂ + -(a₂ * b₁)) + (-c₂ + a₂ * b₂) := (add_assoc _ _ _).symm
  have hzero : (a₁ - a₂) * (b₂ - b₁) = 0 := by
    rw [sub_mul', hd1, hd2, sub_self']
  rcases hdom _ _ hzero with ha | hb
  · exact Or.inl (sub_eq_zero_imp_eq ha)
  · exact Or.inr (sub_eq_zero_imp_eq hb).symm

private theorem part3_sixCycle :
    ∀ (R : Type) [CommRing R] [DecidableEq R],
      (1 : R) ≠ 0 → (2 : R) ≠ 0 →
      (∀ v : Vertex R, bdry1 (uniformSixCycle (R := R)) v = 0) ∧
      eval1 (uniformSixCycle (R := R)) (0, 0, 0) = 1 := by
  intro R _ _ h1 h2
  refine ⟨?_, ?_⟩
  · intro v
    dsimp only [uniformSixCycle]
    rw [bdry1_pair, bdry1_pair, bdry1_pair]
    dsimp only [bdry1]
    have hsub1 : (1 : R) - (-1) = 2 := by
      rw [sub_eq_add_neg, neg_neg', ← two_eq_one_add_one]
    have hsub2 : (0 : R) - 2 * (-1) = 2 := by
      rw [mul_neg', mul_one, sub_eq_add_neg, neg_neg', zero_add]
    simp only [zero_mul, mul_zero, one_mul, sub_self', hsub1, hsub2]
    exact cancel_3cycle _ _ _
  · dsimp only [uniformSixCycle, eval1]
    have he2 : ((0, 0, 0) : R × R × R) ≠ (0, 1, 0) := fun h => by
      injection h with _ hbc; injection hbc with hb _; exact h1 hb.symm
    have he3 : ((0, 0, 0) : R × R × R) ≠ (1, 1, 1) := fun h => by
      injection h with ha _; exact h1 ha.symm
    have he4 : ((0, 0, 0) : R × R × R) ≠ (1, -1, 1) := fun h => by
      injection h with ha _; exact h1 ha.symm
    have he5 : ((0, 0, 0) : R × R × R) ≠ (2, -1, 0) := fun h => by
      injection h with ha _; exact h2 ha.symm
    have he6 : ((0, 0, 0) : R × R × R) ≠ (2, 0, 0) := fun h => by
      injection h with ha _; exact h2 ha.symm
    simp only [he2, he3, he4, he5, he6, ↓reduceIte]
    rfl

private theorem part3_f2 :
    (∀ v : Vertex Bool, bdry1F2 f2EightCycle v = 0) ∧
    eval1 f2EightCycle (false, false, false) = 1 ∧
    ¬ ∃ a₁ a₂ a₃ : Bool, a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₁ ≠ a₃ := by
  refine ⟨?_, rfl, ?_⟩
  · intro v
    rcases v with ⟨a, b⟩ | ⟨a, b⟩ <;> cases a <;> cases b <;> rfl
  · rintro ⟨a₁, a₂, a₃, h1, h2, h3⟩
    cases a₁ <;> cases a₂ <;> cases a₃ <;> simp at h1 h2 h3

/-! ### Part 4: Finite-Field Euler Characteristic / Top Homology Rank -/

private theorem part4_euler :
    (∀ q : Int, q * q * q - 2 * (q * q) + 1 = (q - 1) * (q * q - q - 1)) ∧
    (∀ q : Int, q ≥ 2 → q * q * q - 2 * (q * q) + 1 ≥ 1) ∧
    ((2 : Int) * 2 * 2 - 2 * (2 * 2) + 1 = 1) ∧
    ((3 : Int) * 3 * 3 - 2 * (3 * 3) + 1 = 10) := by
  have hfac : ∀ q : Int, q * q * q - 2 * (q * q) + 1 = (q - 1) * (q * q - q - 1) := by
    intro q
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_assoc]
    have h2 : 2 * (q * q) = q * q + q * q := by omega
    omega
  refine ⟨hfac, ?_, rfl, rfl⟩
  intro q hq
  rw [hfac]
  have h1 : 1 ≤ q - 1 := by omega
  have h2 : 1 ≤ q * q - q - 1 := by
    have hq2 : q * (q - 1) ≥ 2 := by
      have : 2 * 1 ≤ q * (q - 1) := Int.mul_le_mul hq h1 (by omega) (by omega)
      omega
    rw [Int.mul_sub, Int.mul_one] at hq2
    omega
  have hmul : 1 * 1 ≤ (q - 1) * (q * q - q - 1) :=
    Int.mul_le_mul h1 h2 (by omega) (by omega)
  omega

end OMA.S_mo_351456

theorem OMA.solution : type_of% @OMA.S_mo_351456.main :=
  ⟨OMA.S_mo_351456.part1, OMA.S_mo_351456.part2,
   ⟨OMA.S_mo_351456.part3_no4cycle, OMA.S_mo_351456.part3_sixCycle, OMA.S_mo_351456.part3_f2⟩,
   OMA.S_mo_351456.part4_euler⟩
