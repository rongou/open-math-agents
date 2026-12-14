import OMAStatements.S_mo_291280

namespace OMA.P_mo_291280

open OMA.S_mo_291280

/-! ### Elementary commutative ring and module lemmas -/

private theorem r_right_distrib (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm (R.add a b) c, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_add_right_neg (R : CommRingData) (a : R.Carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem r_add_left_cancel (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_neg_unique (R : CommRingData) {a b : R.Carrier}
    (h : R.add a b = R.zero) : b = R.neg a := by
  apply r_add_left_cancel R (a := a)
  rw [h, r_add_right_neg]

private theorem r_neg_zero (R : CommRingData) : R.neg R.zero = R.zero :=
  (r_neg_unique R (R.zero_add R.zero)).symm

private theorem r_neg_neg (R : CommRingData) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (r_neg_unique R (R.add_left_neg a)).symm

private theorem r_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply r_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, R.add_zero]

private theorem r_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply r_neg_unique R
  rw [← R.left_distrib, r_add_right_neg, r_mul_zero]

private theorem r_neg_mul (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_neg_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

private theorem r_neg_add (R : CommRingData) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply r_neg_unique R
  rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc,
    r_add_right_neg, R.add_zero, r_add_right_neg]

private theorem r_add_four_swap (R : CommRingData) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d]

private theorem r_cancel_pair_left (R : CommRingData) (a b c : R.Carrier) :
    R.add (R.add a b) (R.add c (R.neg b)) = R.add a c := by
  rw [r_add_four_swap, r_add_right_neg, R.add_zero]

private theorem r_cancel_pair_right (R : CommRingData) (a b c : R.Carrier) :
    R.add (R.add a b) (R.add (R.neg a) c) = R.add b c := by
  rw [r_add_four_swap, r_add_right_neg, R.zero_add]

private theorem m_add_right_neg {R : CommRingData} (V : RingModule R) (u : V.Vec) :
    V.add u (V.neg u) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem m_add_left_cancel {R : CommRingData} (V : RingModule R) {u v w : V.Vec}
    (h : V.add u v = V.add u w) : v = w := by
  have h1 := congrArg (V.add (V.neg u)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

private theorem m_zero_smul {R : CommRingData} (V : RingModule R) (u : V.Vec) :
    V.smul R.zero u = V.zero := by
  apply m_add_left_cancel V (u := V.smul R.zero u)
  rw [← V.add_smul, R.zero_add, V.add_zero]

private theorem m_add_four_swap {R : CommRingData} (V : RingModule R) (a b c d : V.Vec) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d]

private theorem r_neg_sub {R : CommRingData} (a b : R.Carrier) :
    R.neg (R.add a (R.neg b)) = R.add b (R.neg a) := by
  rw [r_neg_add, r_neg_neg, R.add_comm]

/-! ### Part 1: Orthogonality and isometry of the total gluing map -/

theorem part1_gluing_isometry (R : CommRingData) (c : CutoffPair R) :
    (∀ (V : RingModule R) (p : V.Vec × V.Vec),
      totalGluingAdj V c (totalGluing V c p) = p ∧
      totalGluing V c (totalGluingAdj V c p) = p) ∧
    (∀ x y : R.Carrier × R.Carrier,
      pairInner R (totalGluing (selfModule R) c x) (totalGluing (selfModule R) c y) =
        pairInner R x y) := by
  constructor
  · intro V p
    rcases p with ⟨u, v⟩
    constructor
    · unfold totalGluingAdj totalGluing
      dsimp only
      apply Prod.ext
      · dsimp only
        rw [V.smul_add, V.smul_add, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul,
          m_add_four_swap, ← V.add_smul, ← V.add_smul,
          r_neg_mul_neg, c.sq_sum, V.one_smul,
          r_neg_mul, R.mul_comm c.φ₂ c.φ₁, r_add_right_neg, m_zero_smul, V.add_zero]
      · dsimp only
        rw [V.smul_add, V.smul_add, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul,
          m_add_four_swap, ← V.add_smul, ← V.add_smul,
          r_mul_neg, R.mul_comm c.φ₂ c.φ₁, r_add_right_neg, m_zero_smul, V.zero_add,
          R.add_comm (R.mul c.φ₂ c.φ₂), c.sq_sum, V.one_smul]
    · unfold totalGluing totalGluingAdj
      dsimp only
      apply Prod.ext
      · dsimp only
        rw [V.smul_add, V.smul_add, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul,
          m_add_four_swap, ← V.add_smul, ← V.add_smul,
          c.sq_sum, V.one_smul,
          r_mul_neg, R.mul_comm c.φ₂ c.φ₁, R.add_left_neg, m_zero_smul, V.add_zero]
      · dsimp only
        rw [V.smul_add, V.smul_add, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul,
          m_add_four_swap, ← V.add_smul, ← V.add_smul,
          r_neg_mul, R.mul_comm c.φ₁ c.φ₂, R.add_left_neg, m_zero_smul, V.zero_add,
          r_neg_mul_neg, R.add_comm (R.mul c.φ₂ c.φ₂), c.sq_sum, V.one_smul]
  · intro x y
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    unfold pairInner totalGluing selfModule
    dsimp only
    have hterm1 :
        R.mul (R.add (R.mul c.φ₁ x₁) (R.mul c.φ₂ x₂)) (R.add (R.mul c.φ₁ y₁) (R.mul c.φ₂ y₂)) =
        R.add
          (R.add (R.mul (R.mul c.φ₁ c.φ₁) (R.mul x₁ y₁)) (R.mul (R.mul c.φ₁ c.φ₂) (R.mul x₁ y₂)))
          (R.add (R.mul (R.mul c.φ₂ c.φ₁) (R.mul x₂ y₁)) (R.mul (R.mul c.φ₂ c.φ₂) (R.mul x₂ y₂))) := by
      rw [r_right_distrib, R.left_distrib, R.left_distrib]
      have h11 : R.mul (R.mul c.φ₁ x₁) (R.mul c.φ₁ y₁) = R.mul (R.mul c.φ₁ c.φ₁) (R.mul x₁ y₁) := by
        rw [R.mul_assoc, ← R.mul_assoc x₁ c.φ₁ y₁, R.mul_comm x₁ c.φ₁, R.mul_assoc c.φ₁ x₁ y₁, ← R.mul_assoc]
      have h12 : R.mul (R.mul c.φ₁ x₁) (R.mul c.φ₂ y₂) = R.mul (R.mul c.φ₁ c.φ₂) (R.mul x₁ y₂) := by
        rw [R.mul_assoc, ← R.mul_assoc x₁ c.φ₂ y₂, R.mul_comm x₁ c.φ₂, R.mul_assoc c.φ₂ x₁ y₂, ← R.mul_assoc]
      have h21 : R.mul (R.mul c.φ₂ x₂) (R.mul c.φ₁ y₁) = R.mul (R.mul c.φ₂ c.φ₁) (R.mul x₂ y₁) := by
        rw [R.mul_assoc, ← R.mul_assoc x₂ c.φ₁ y₁, R.mul_comm x₂ c.φ₁, R.mul_assoc c.φ₁ x₂ y₁, ← R.mul_assoc]
      have h22 : R.mul (R.mul c.φ₂ x₂) (R.mul c.φ₂ y₂) = R.mul (R.mul c.φ₂ c.φ₂) (R.mul x₂ y₂) := by
        rw [R.mul_assoc, ← R.mul_assoc x₂ c.φ₂ y₂, R.mul_comm x₂ c.φ₂, R.mul_assoc c.φ₂ x₂ y₂, ← R.mul_assoc]
      rw [h11, h12, h21, h22]
    have hterm2 :
        R.mul (R.add (R.mul (R.neg c.φ₂) x₁) (R.mul c.φ₁ x₂))
          (R.add (R.mul (R.neg c.φ₂) y₁) (R.mul c.φ₁ y₂)) =
        R.add
          (R.add (R.mul (R.mul c.φ₂ c.φ₂) (R.mul x₁ y₁))
            (R.neg (R.mul (R.mul c.φ₁ c.φ₂) (R.mul x₁ y₂))))
          (R.add (R.neg (R.mul (R.mul c.φ₂ c.φ₁) (R.mul x₂ y₁)))
            (R.mul (R.mul c.φ₁ c.φ₁) (R.mul x₂ y₂))) := by
      rw [r_right_distrib, R.left_distrib, R.left_distrib]
      have h11 : R.mul (R.mul (R.neg c.φ₂) x₁) (R.mul (R.neg c.φ₂) y₁) =
          R.mul (R.mul c.φ₂ c.φ₂) (R.mul x₁ y₁) := by
        rw [R.mul_assoc, ← R.mul_assoc x₁ (R.neg c.φ₂) y₁, R.mul_comm x₁ (R.neg c.φ₂),
          R.mul_assoc (R.neg c.φ₂) x₁ y₁, ← R.mul_assoc, r_neg_mul_neg]
      have h12 : R.mul (R.mul (R.neg c.φ₂) x₁) (R.mul c.φ₁ y₂) =
          R.neg (R.mul (R.mul c.φ₁ c.φ₂) (R.mul x₁ y₂)) := by
        rw [R.mul_assoc, ← R.mul_assoc x₁ c.φ₁ y₂, R.mul_comm x₁ c.φ₁,
          R.mul_assoc c.φ₁ x₁ y₂, ← R.mul_assoc, r_neg_mul, R.mul_comm c.φ₂ c.φ₁, r_neg_mul]
      have h21 : R.mul (R.mul c.φ₁ x₂) (R.mul (R.neg c.φ₂) y₁) =
          R.neg (R.mul (R.mul c.φ₂ c.φ₁) (R.mul x₂ y₁)) := by
        rw [R.mul_assoc, ← R.mul_assoc x₂ (R.neg c.φ₂) y₁, R.mul_comm x₂ (R.neg c.φ₂),
          R.mul_assoc (R.neg c.φ₂) x₂ y₁, ← R.mul_assoc, r_mul_neg, R.mul_comm c.φ₁ c.φ₂, r_neg_mul]
      have h22 : R.mul (R.mul c.φ₁ x₂) (R.mul c.φ₁ y₂) =
          R.mul (R.mul c.φ₁ c.φ₁) (R.mul x₂ y₂) := by
        rw [R.mul_assoc, ← R.mul_assoc x₂ c.φ₁ y₂, R.mul_comm x₂ c.φ₁,
          R.mul_assoc c.φ₁ x₂ y₂, ← R.mul_assoc]
      rw [h11, h12, h21, h22]
    rw [hterm1, hterm2, r_add_four_swap, r_cancel_pair_left, r_cancel_pair_right,
      ← r_right_distrib, ← r_right_distrib,
      c.sq_sum, R.one_mul, R.add_comm (R.mul c.φ₂ c.φ₂), c.sq_sum, R.one_mul]

/-! ### Part 2: Exact commutator decomposition, Lagrange identity, and support -/

private theorem lagrange_identity (R : CommRingData) (c : CutoffPair R) :
    R.mul (cutoffOmega c) (cutoffOmega c) =
      R.add (R.mul c.dφ₁ c.dφ₁) (R.mul c.dφ₂ c.dφ₂) := by
  let a := c.φ₁
  let b := c.φ₂
  let u := c.dφ₁
  let v := c.dφ₂
  have h1 : R.mul (R.add (R.mul a u) (R.mul b v)) (R.add (R.mul a u) (R.mul b v)) = R.zero := by
    change R.mul (R.add (R.mul c.φ₁ c.dφ₁) (R.mul c.φ₂ c.dφ₂))
      (R.add (R.mul c.φ₁ c.dφ₁) (R.mul c.φ₂ c.dφ₂)) = R.zero
    rw [c.deriv_orth, r_zero_mul]
  have hexp1 :
      R.mul (R.add (R.mul a u) (R.mul b v)) (R.add (R.mul a u) (R.mul b v)) =
      R.add
        (R.add (R.mul (R.mul a a) (R.mul u u)) (R.mul (R.mul a b) (R.mul u v)))
        (R.add (R.mul (R.mul a b) (R.mul u v)) (R.mul (R.mul b b) (R.mul v v))) := by
    rw [r_right_distrib, R.left_distrib, R.left_distrib]
    have h_au_au : R.mul (R.mul a u) (R.mul a u) = R.mul (R.mul a a) (R.mul u u) := by
      rw [R.mul_assoc, ← R.mul_assoc u a u, R.mul_comm u a, R.mul_assoc a u u, ← R.mul_assoc]
    have h_au_bv : R.mul (R.mul a u) (R.mul b v) = R.mul (R.mul a b) (R.mul u v) := by
      rw [R.mul_assoc, ← R.mul_assoc u b v, R.mul_comm u b, R.mul_assoc b u v, ← R.mul_assoc]
    have h_bv_au : R.mul (R.mul b v) (R.mul a u) = R.mul (R.mul a b) (R.mul u v) := by
      rw [R.mul_comm, h_au_bv]
    have h_bv_bv : R.mul (R.mul b v) (R.mul b v) = R.mul (R.mul b b) (R.mul v v) := by
      rw [R.mul_assoc, ← R.mul_assoc v b v, R.mul_comm v b, R.mul_assoc b v v, ← R.mul_assoc]
    rw [h_au_au, h_au_bv, h_bv_au, h_bv_bv]
  have hexp2 :
      R.mul (cutoffOmega c) (cutoffOmega c) =
      R.add
        (R.add (R.mul (R.mul a a) (R.mul v v)) (R.neg (R.mul (R.mul a b) (R.mul u v))))
        (R.add (R.neg (R.mul (R.mul a b) (R.mul u v))) (R.mul (R.mul b b) (R.mul u u))) := by
    unfold cutoffOmega
    change R.mul (R.add (R.mul a v) (R.neg (R.mul b u)))
      (R.add (R.mul a v) (R.neg (R.mul b u))) = _
    rw [r_right_distrib, R.left_distrib, R.left_distrib]
    have h_av_av : R.mul (R.mul a v) (R.mul a v) = R.mul (R.mul a a) (R.mul v v) := by
      rw [R.mul_assoc, ← R.mul_assoc v a v, R.mul_comm v a, R.mul_assoc a v v, ← R.mul_assoc]
    have h_av_bu : R.mul (R.mul a v) (R.neg (R.mul b u)) =
        R.neg (R.mul (R.mul a b) (R.mul u v)) := by
      rw [r_mul_neg, R.mul_assoc, ← R.mul_assoc v b u, R.mul_comm v b,
        R.mul_assoc b v u, R.mul_comm v u, ← R.mul_assoc]
    have h_bu_av : R.mul (R.neg (R.mul b u)) (R.mul a v) =
        R.neg (R.mul (R.mul a b) (R.mul u v)) := by
      rw [R.mul_comm, h_av_bu]
    have h_bu_bu : R.mul (R.neg (R.mul b u)) (R.neg (R.mul b u)) =
        R.mul (R.mul b b) (R.mul u u) := by
      rw [r_neg_mul_neg, R.mul_assoc, ← R.mul_assoc u b u, R.mul_comm u b,
        R.mul_assoc b u u, ← R.mul_assoc]
    rw [h_av_av, h_av_bu, h_bu_av, h_bu_bu]
  have hsum :
      R.add
        (R.mul (R.add (R.mul a u) (R.mul b v)) (R.add (R.mul a u) (R.mul b v)))
        (R.mul (cutoffOmega c) (cutoffOmega c)) =
      R.add (R.mul u u) (R.mul v v) := by
    rw [hexp1, hexp2, r_add_four_swap, r_cancel_pair_left, r_cancel_pair_right,
      R.add_comm (R.mul (R.mul b b) (R.mul v v)), r_add_four_swap,
      ← r_right_distrib, ← r_right_distrib]
    change R.add (R.mul (R.add (R.mul c.φ₁ c.φ₁) (R.mul c.φ₂ c.φ₂)) (R.mul u u))
      (R.mul (R.add (R.mul c.φ₁ c.φ₁) (R.mul c.φ₂ c.φ₂)) (R.mul v v)) = _
    rw [c.sq_sum, R.one_mul, R.one_mul]
  rw [h1, R.zero_add] at hsum
  exact hsum

theorem part2_commutator_and_lagrange (R : CommRingData) (c : CutoffPair R) :
    (∀ (V : RingModule R) (D : FirstOrderOp V c) (p : V.Vec × V.Vec),
      let q := totalGluing V c p
      let r := totalGluingAdj V c (D.apply q.1, D.apply q.2)
      let k := gluingPerturb V c p
      r = (V.add (D.apply p.1) k.1, V.add (D.apply p.2) k.2)) ∧
    (R.mul (cutoffOmega c) (cutoffOmega c) =
      R.add (R.mul c.dφ₁ c.dφ₁) (R.mul c.dφ₂ c.dφ₂)) ∧
    (∀ x : R.Carrier × R.Carrier,
      pairInner R (gluingPerturb (selfModule R) c x) (gluingPerturb (selfModule R) c x) =
        R.mul (R.add (R.mul c.dφ₁ c.dφ₁) (R.mul c.dφ₂ c.dφ₂)) (pairInner R x x)) ∧
    (c.dφ₁ = R.zero → c.dφ₂ = R.zero →
      ∀ (V : RingModule R) (p : V.Vec × V.Vec),
        gluingPerturb V c p = (V.zero, V.zero)) := by
  refine ⟨?_, lagrange_identity R c, ?_, ?_⟩
  · intro V D p
    rcases p with ⟨u, v⟩
    dsimp only [totalGluing, totalGluingAdj, gluingPerturb]
    rw [D.map_add, D.map_add, D.leibniz_φ₁, D.leibniz_φ₂, D.leibniz_neg_φ₂, D.leibniz_φ₁]
    apply Prod.ext
    · -- First component: D u + ω · v
      dsimp only
      rw [V.smul_add, V.smul_add, V.smul_add, V.smul_add, V.smul_add, V.smul_add,
        ← V.mul_smul, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul,
        ← V.mul_smul, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul]
      -- Group derivative (zero-order) terms vs D (first-order) terms
      have hre1 :
          V.add (V.add (V.smul (R.mul c.φ₁ c.dφ₁) u) (V.smul (R.mul c.φ₁ c.φ₁) (D.apply u)))
            (V.add (V.smul (R.mul c.φ₁ c.dφ₂) v) (V.smul (R.mul c.φ₁ c.φ₂) (D.apply v))) =
          V.add (V.add (V.smul (R.mul c.φ₁ c.φ₁) (D.apply u)) (V.smul (R.mul c.φ₁ c.φ₂) (D.apply v)))
            (V.add (V.smul (R.mul c.φ₁ c.dφ₁) u) (V.smul (R.mul c.φ₁ c.dφ₂) v)) := by
        rw [m_add_four_swap, V.add_comm]
      have hre2 :
          V.add (V.add (V.smul (R.mul (R.neg c.φ₂) (R.neg c.dφ₂)) u)
              (V.smul (R.mul (R.neg c.φ₂) (R.neg c.φ₂)) (D.apply u)))
            (V.add (V.smul (R.mul (R.neg c.φ₂) c.dφ₁) v)
              (V.smul (R.mul (R.neg c.φ₂) c.φ₁) (D.apply v))) =
          V.add
            (V.add (V.smul (R.mul (R.neg c.φ₂) (R.neg c.φ₂)) (D.apply u))
              (V.smul (R.mul (R.neg c.φ₂) c.φ₁) (D.apply v)))
            (V.add (V.smul (R.mul (R.neg c.φ₂) (R.neg c.dφ₂)) u)
              (V.smul (R.mul (R.neg c.φ₂) c.dφ₁) v)) := by
        rw [m_add_four_swap, V.add_comm]
      rw [hre1, hre2, m_add_four_swap]
      congr 1
      · rw [m_add_four_swap, ← V.add_smul, ← V.add_smul,
          r_neg_mul_neg, c.sq_sum, V.one_smul,
          r_neg_mul, R.mul_comm c.φ₂ c.φ₁, r_add_right_neg, m_zero_smul, V.add_zero]
      · rw [m_add_four_swap, ← V.add_smul, ← V.add_smul,
          r_neg_mul_neg, c.deriv_orth, m_zero_smul, V.zero_add, r_neg_mul]
        rfl
    · -- Second component: D v + (-ω) · u
      dsimp only
      rw [V.smul_add, V.smul_add, V.smul_add, V.smul_add, V.smul_add, V.smul_add,
        ← V.mul_smul, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul,
        ← V.mul_smul, ← V.mul_smul, ← V.mul_smul, ← V.mul_smul]
      have hre1 :
          V.add (V.add (V.smul (R.mul c.φ₂ c.dφ₁) u) (V.smul (R.mul c.φ₂ c.φ₁) (D.apply u)))
            (V.add (V.smul (R.mul c.φ₂ c.dφ₂) v) (V.smul (R.mul c.φ₂ c.φ₂) (D.apply v))) =
          V.add (V.add (V.smul (R.mul c.φ₂ c.φ₁) (D.apply u)) (V.smul (R.mul c.φ₂ c.φ₂) (D.apply v)))
            (V.add (V.smul (R.mul c.φ₂ c.dφ₁) u) (V.smul (R.mul c.φ₂ c.dφ₂) v)) := by
        rw [m_add_four_swap, V.add_comm]
      have hre2 :
          V.add (V.add (V.smul (R.mul c.φ₁ (R.neg c.dφ₂)) u)
              (V.smul (R.mul c.φ₁ (R.neg c.φ₂)) (D.apply u)))
            (V.add (V.smul (R.mul c.φ₁ c.dφ₁) v)
              (V.smul (R.mul c.φ₁ c.φ₁) (D.apply v))) =
          V.add
            (V.add (V.smul (R.mul c.φ₁ (R.neg c.φ₂)) (D.apply u))
              (V.smul (R.mul c.φ₁ c.φ₁) (D.apply v)))
            (V.add (V.smul (R.mul c.φ₁ (R.neg c.dφ₂)) u)
              (V.smul (R.mul c.φ₁ c.dφ₁) v)) := by
        rw [m_add_four_swap, V.add_comm]
      rw [hre1, hre2, m_add_four_swap]
      congr 1
      · rw [m_add_four_swap, ← V.add_smul, ← V.add_smul,
          r_mul_neg, R.mul_comm c.φ₂ c.φ₁, r_add_right_neg, m_zero_smul, V.zero_add,
          R.add_comm (R.mul c.φ₂ c.φ₂), c.sq_sum, V.one_smul]
      · rw [m_add_four_swap, ← V.add_smul, ← V.add_smul,
          R.add_comm (R.mul c.φ₂ c.dφ₂), c.deriv_orth, m_zero_smul, V.add_zero,
          r_mul_neg]
        have hneg_omega : R.add (R.mul c.φ₂ c.dφ₁) (R.neg (R.mul c.φ₁ c.dφ₂)) =
            R.neg (cutoffOmega c) := (r_neg_sub (R.mul c.φ₁ c.dφ₂) (R.mul c.φ₂ c.dφ₁)).symm
        rw [hneg_omega]
  · intro x
    rcases x with ⟨x₁, x₂⟩
    unfold pairInner gluingPerturb selfModule
    dsimp only
    have h1 : R.mul (R.mul (cutoffOmega c) x₂) (R.mul (cutoffOmega c) x₂) =
        R.mul (R.mul (cutoffOmega c) (cutoffOmega c)) (R.mul x₂ x₂) := by
      rw [R.mul_assoc, ← R.mul_assoc x₂ (cutoffOmega c) x₂, R.mul_comm x₂ (cutoffOmega c),
        R.mul_assoc (cutoffOmega c) x₂ x₂, ← R.mul_assoc]
    have h2 : R.mul (R.mul (R.neg (cutoffOmega c)) x₁) (R.mul (R.neg (cutoffOmega c)) x₁) =
        R.mul (R.mul (cutoffOmega c) (cutoffOmega c)) (R.mul x₁ x₁) := by
      rw [R.mul_assoc, ← R.mul_assoc x₁ (R.neg (cutoffOmega c)) x₁,
        R.mul_comm x₁ (R.neg (cutoffOmega c)), R.mul_assoc (R.neg (cutoffOmega c)) x₁ x₁,
        ← R.mul_assoc, r_neg_mul_neg]
    rw [h1, h2, R.add_comm, ← R.left_distrib, lagrange_identity R c]
  · intro hd1 hd2 V p
    rcases p with ⟨u, v⟩
    unfold gluingPerturb cutoffOmega
    rw [hd1, hd2, r_mul_zero, r_mul_zero, r_neg_zero, R.zero_add, r_neg_zero,
      m_zero_smul, m_zero_smul]

/-! ### Part 3: Fredholm index additivity and surjectivity kernel gluing -/

private theorem ofNat_add_eq (x y : Nat) :
    ((x + y : Nat) : Int) = (x : Int) + (y : Int) := rfl

private theorem int_sub_eq_add_sub (a b c d : Nat) :
    ((a + b : Nat) : Int) - ((c + d : Nat) : Int) =
      ((a : Int) - (c : Int)) + ((b : Int) - (d : Int)) := by
  rw [ofNat_add_eq, ofNat_add_eq]
  have h1 : (a : Int) + (b : Int) - ((c : Int) + (d : Int)) =
      (a : Int) + (b : Int) + (-(c : Int) + -(d : Int)) := by
    rw [Int.sub_eq_add_neg, Int.neg_add]
  rw [h1]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.add_assoc, Int.add_assoc]
  congr 1
  rw [← Int.add_assoc (b : Int) (-(c : Int)) (-(d : Int)),
    Int.add_comm (b : Int) (-(c : Int)), Int.add_assoc]

theorem part3_fredholm_index (F : FredholmSystem) (D₁ D₂ D_sharp D_tube : F.Op)
    (hF1 : F.IsFredholm D₁) (hF2 : F.IsFredholm D₂)
    (hFs : F.IsFredholm D_sharp) (hInv : F.IsInvertible D_tube)
    (hrel : F.conjugate (F.oplus D_sharp D_tube) = F.perturb (F.oplus D₁ D₂)) :
    fredIndex F D_sharp = fredIndex F D₁ + fredIndex F D₂ ∧
    (F.IsSurjective D₁ → F.IsSurjective D₂ →
      F.IsSurjective (F.perturb (F.oplus D₁ D₂)) →
      F.IsSurjective D_sharp ∧ F.kerDim D_sharp = F.kerDim D₁ + F.kerDim D₂) := by
  have hFt : F.IsFredholm D_tube := F.inv_fred D_tube hInv
  have hFst : F.IsFredholm (F.oplus D_sharp D_tube) := F.oplus_fred D_sharp D_tube hFs hFt
  have hF12 : F.IsFredholm (F.oplus D₁ D₂) := F.oplus_fred D₁ D₂ hF1 hF2
  have hidx_tube : fredIndex F D_tube = (0 : Int) := by
    unfold fredIndex
    rw [F.inv_ker_zero D_tube hInv, F.inv_coker_zero D_tube hInv]
    rfl
  have hidx_st : fredIndex F (F.oplus D_sharp D_tube) =
      fredIndex F D_sharp + fredIndex F D_tube := by
    unfold fredIndex
    rw [F.oplus_ker, F.oplus_coker]
    exact int_sub_eq_add_sub (F.kerDim D_sharp) (F.kerDim D_tube)
      (F.cokerDim D_sharp) (F.cokerDim D_tube)
  have hidx_12 : fredIndex F (F.oplus D₁ D₂) = fredIndex F D₁ + fredIndex F D₂ := by
    unfold fredIndex
    rw [F.oplus_ker, F.oplus_coker]
    exact int_sub_eq_add_sub (F.kerDim D₁) (F.kerDim D₂) (F.cokerDim D₁) (F.cokerDim D₂)
  have hidx_eq : fredIndex F D_sharp = fredIndex F D₁ + fredIndex F D₂ := by
    have h1 : fredIndex F (F.conjugate (F.oplus D_sharp D_tube)) =
        fredIndex F (F.oplus D_sharp D_tube) := F.conj_index (F.oplus D_sharp D_tube) hFst
    have h2 : fredIndex F (F.perturb (F.oplus D₁ D₂)) =
        fredIndex F (F.oplus D₁ D₂) := F.perturb_index (F.oplus D₁ D₂) hF12
    have h3 : fredIndex F (F.oplus D_sharp D_tube) = fredIndex F (F.oplus D₁ D₂) := by
      rw [← h1, hrel, h2]
    rw [hidx_st, hidx_tube, Int.add_zero, hidx_12] at h3
    exact h3
  refine ⟨hidx_eq, ?_⟩
  intro hS1 hS2 hSp
  have hSconj : F.IsSurjective (F.conjugate (F.oplus D_sharp D_tube)) := by
    rw [hrel]; exact hSp
  have hSst : F.IsSurjective (F.oplus D_sharp D_tube) :=
    F.conj_surj (F.oplus D_sharp D_tube) hSconj
  have hcoker_st : F.cokerDim (F.oplus D_sharp D_tube) = 0 :=
    (F.surj_iff_coker_zero (F.oplus D_sharp D_tube)).mp hSst
  rw [F.oplus_coker, F.inv_coker_zero D_tube hInv, Nat.add_zero] at hcoker_st
  have hSs : F.IsSurjective D_sharp := (F.surj_iff_coker_zero D_sharp).mpr hcoker_st
  refine ⟨hSs, ?_⟩
  have hc1 : F.cokerDim D₁ = 0 := (F.surj_iff_coker_zero D₁).mp hS1
  have hc2 : F.cokerDim D₂ = 0 := (F.surj_iff_coker_zero D₂).mp hS2
  have hker_int : (F.kerDim D_sharp : Int) = ((F.kerDim D₁ + F.kerDim D₂ : Nat) : Int) := by
    unfold fredIndex at hidx_eq
    have hz : ((0 : Nat) : Int) = (0 : Int) := rfl
    rw [hcoker_st, hc1, hc2, hz, Int.sub_zero, Int.sub_zero, Int.sub_zero] at hidx_eq
    rw [ofNat_add_eq]
    exact hidx_eq
  exact Int.ofNat.inj hker_int

end OMA.P_mo_291280

theorem OMA.solution : type_of% @OMA.S_mo_291280.main :=
  ⟨OMA.P_mo_291280.part1_gluing_isometry,
   OMA.P_mo_291280.part2_commutator_and_lagrange,
   OMA.P_mo_291280.part3_fredholm_index⟩
