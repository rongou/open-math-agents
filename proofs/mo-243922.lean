import OMAStatements.S_mo_243922

open OMA.S_mo_243922

namespace OMA.P_mo_243922

/-! ### 0. Abelian Group Arithmetic Helpers -/

private theorem ab_add_left_comm (A : AbGrp) (a b c : A.Carrier) :
    A.add a (A.add b c) = A.add b (A.add a c) := by
  rw [← A.add_assoc, A.add_comm a b, A.add_assoc]

private theorem ab_add_right_comm (A : AbGrp) (a b c : A.Carrier) :
    A.add (A.add a b) c = A.add (A.add a c) b := by
  rw [A.add_assoc, A.add_comm b c, ← A.add_assoc]

private theorem ab_add_left_cancel (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h' := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h'
  exact h'

private theorem ab_add_right_cancel (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a c = A.add b c) : a = b := by
  rw [A.add_comm a c, A.add_comm b c] at h
  exact ab_add_left_cancel A h

private theorem ab_neg_unique (A : AbGrp) {a b : A.Carrier}
    (h : A.add a b = A.zero) : b = A.neg a := by
  apply ab_add_left_cancel A (a := a)
  rw [h, A.add_neg]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero :=
  (ab_neg_unique A (A.add_zero A.zero)).symm

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a :=
  (ab_neg_unique A (A.neg_add a)).symm

private theorem ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_unique A
  rw [A.add_assoc, ab_add_left_comm A b (A.neg a), A.add_neg, A.add_zero, A.add_neg]

private theorem ab_sub_eq_sub_iff (A : AbGrp) (a b c d : A.Carrier) :
    A.add a (A.neg b) = A.add c (A.neg d) ↔ A.add a d = A.add c b := by
  constructor
  · intro h
    have h' := congrArg (fun t => A.add (A.add t b) d) h
    rw [A.add_assoc a (A.neg b) b, A.neg_add, A.add_zero] at h'
    rw [ab_add_right_comm A (A.add c (A.neg d)) b d,
        A.add_assoc c (A.neg d) d, A.neg_add, A.add_zero] at h'
    exact h'
  · intro h
    apply ab_add_right_cancel A (c := A.add b d)
    rw [← A.add_assoc (A.add a (A.neg b)) b d, A.add_assoc a (A.neg b) b, A.neg_add, A.add_zero]
    rw [A.add_comm b d, ← A.add_assoc (A.add c (A.neg d)) d b,
        A.add_assoc c (A.neg d) d, A.neg_add, A.add_zero]
    exact h

private theorem ab_sub_eq_zero_iff (A : AbGrp) (a b : A.Carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg (fun t => A.add t b) h
    rw [A.add_assoc, A.neg_add, A.add_zero, A.zero_add] at h'
    exact h'
  · intro h
    rw [h, A.add_neg]

private theorem ab_nsmul_zero (A : AbGrp) : ∀ n, A.nsmul n A.zero = A.zero
  | 0 => rfl
  | n + 1 => by simp [AbGrp.nsmul, ab_nsmul_zero A n, A.add_zero]

private theorem ab_nsmul_add (A : AbGrp) (a : A.Carrier) (m : Nat) :
    ∀ n, A.nsmul (m + n) a = A.add (A.nsmul m a) (A.nsmul n a)
  | 0 => by simp [AbGrp.nsmul, A.add_zero]
  | n + 1 => by
    rw [Nat.add_succ, AbGrp.nsmul, AbGrp.nsmul, ab_nsmul_add A a m n, A.add_assoc]

private theorem ab_nsmul_mul (A : AbGrp) (a : A.Carrier) (m : Nat) :
    ∀ n, A.nsmul (m * n) a = A.nsmul n (A.nsmul m a)
  | 0 => rfl
  | n + 1 => by
    rw [Nat.mul_succ, ab_nsmul_add, ab_nsmul_mul A a m n, AbGrp.nsmul]

private theorem ab_nsmul_mod (A : AbGrp) {n : Nat} {a : A.Carrier}
    (ha : A.nsmul n a = A.zero) (k : Nat) :
    A.nsmul (k % n) a = A.nsmul k a := by
  calc A.nsmul (k % n) a
    _ = A.add A.zero (A.nsmul (k % n) a) := (A.zero_add _).symm
    _ = A.add (A.nsmul (n * (k / n)) a) (A.nsmul (k % n) a) := by
        rw [ab_nsmul_mul, ha, ab_nsmul_zero]
    _ = A.nsmul (n * (k / n) + k % n) a := (ab_nsmul_add A a _ _).symm
    _ = A.nsmul k a := by rw [Nat.div_add_mod]

/-! ### 1. Part 1: Commutator Pairing Invariant & `Z₂ × Z₂` Characterization -/

private theorem commPairing_self (G A : AbGrp) (ω : Cocycle2 G.toGrp A) (x : G.Carrier) :
    commPairing ω x x = A.zero :=
  A.add_neg (ω.fn x x)

private theorem commPairing_skew (G A : AbGrp) (ω : Cocycle2 G.toGrp A) (x y : G.Carrier) :
    commPairing ω y x = A.neg (commPairing ω x y) := by
  unfold commPairing
  rw [ab_neg_add, ab_neg_neg, A.add_comm]

private theorem commPairing_add_left (G A : AbGrp) (ω : Cocycle2 G.toGrp A)
    (x y z : G.Carrier) :
    commPairing ω (G.add x y) z = A.add (commPairing ω x z) (commPairing ω y z) := by
  unfold commPairing
  have h1 : A.add (ω.fn x y) (ω.fn (G.add x y) z) = A.add (ω.fn y z) (ω.fn x (G.add y z)) :=
    ω.cocycle x y z
  have h2 : A.add (ω.fn x z) (ω.fn (G.add x z) y) = A.add (ω.fn z y) (ω.fn x (G.add z y)) :=
    ω.cocycle x z y
  have h3 : A.add (ω.fn z x) (ω.fn (G.add z x) y) = A.add (ω.fn x y) (ω.fn z (G.add x y)) :=
    ω.cocycle z x y
  rw [G.add_comm z x] at h3
  rw [G.add_comm z y] at h2
  -- Rewrite RHS as `(ω x z + ω y z) - (ω z x + ω z y)`
  have hrhs : A.add (A.add (ω.fn x z) (A.neg (ω.fn z x)))
                    (A.add (ω.fn y z) (A.neg (ω.fn z y))) =
              A.add (A.add (ω.fn x z) (ω.fn y z)) (A.neg (A.add (ω.fn z x) (ω.fn z y))) := by
    rw [ab_neg_add, A.add_assoc (ω.fn x z), ab_add_left_comm A (A.neg (ω.fn z x)) (ω.fn y z),
        ← A.add_assoc (ω.fn x z)]
  rw [hrhs, ab_sub_eq_sub_iff]
  apply ab_add_left_cancel A (a := A.add (ω.fn x y) (ω.fn (G.add x z) y))
  calc
    A.add (A.add (ω.fn x y) (ω.fn (G.add x z) y))
          (A.add (ω.fn (G.add x y) z) (A.add (ω.fn z x) (ω.fn z y)))
      = A.add (A.add (ω.fn x y) (ω.fn (G.add x y) z))
              (A.add (A.add (ω.fn z x) (ω.fn (G.add x z) y)) (ω.fn z y)) := by
        rw [A.add_assoc (ω.fn x y), ab_add_left_comm A (ω.fn (G.add x z) y) (ω.fn (G.add x y) z),
            ← A.add_assoc (ω.fn x y), ← A.add_assoc (ω.fn (G.add x z) y) (ω.fn z x),
            A.add_comm (ω.fn (G.add x z) y) (ω.fn z x)]
    _ = A.add (A.add (ω.fn y z) (ω.fn x (G.add y z)))
              (A.add (A.add (ω.fn x y) (ω.fn z (G.add x y))) (ω.fn z y)) := by
        rw [h1, h3]
    _ = A.add (A.add (ω.fn z y) (ω.fn x (G.add y z)))
              (A.add (ω.fn y z) (A.add (ω.fn x y) (ω.fn z (G.add x y)))) := by
        rw [A.add_comm (A.add (ω.fn x y) (ω.fn z (G.add x y))) (ω.fn z y),
            A.add_assoc (ω.fn y z) (ω.fn x (G.add y z)),
            ← A.add_assoc (ω.fn x (G.add y z)) (ω.fn z y),
            A.add_comm (ω.fn x (G.add y z)) (ω.fn z y),
            ab_add_left_comm A (ω.fn y z) (A.add (ω.fn z y) (ω.fn x (G.add y z)))]
    _ = A.add (A.add (ω.fn x z) (ω.fn (G.add x z) y))
              (A.add (ω.fn y z) (A.add (ω.fn x y) (ω.fn z (G.add x y)))) := by
        rw [← h2]
    _ = A.add (A.add (ω.fn x y) (ω.fn (G.add x z) y))
              (A.add (A.add (ω.fn x z) (ω.fn y z)) (ω.fn z (G.add x y))) := by
        rw [A.add_assoc (ω.fn x z) (ω.fn (G.add x z) y),
            ab_add_left_comm A (ω.fn (G.add x z) y) (ω.fn y z),
            ← A.add_assoc (ω.fn x z) (ω.fn y z),
            ← A.add_assoc (ω.fn (G.add x z) y) (ω.fn x y),
            A.add_comm (ω.fn (G.add x z) y) (ω.fn x y),
            ab_add_left_comm A (A.add (ω.fn x z) (ω.fn y z)) (A.add (ω.fn x y) (ω.fn (G.add x z) y))]

private theorem commPairing_add_right (G A : AbGrp) (ω : Cocycle2 G.toGrp A)
    (x y z : G.Carrier) :
    commPairing ω x (G.add y z) = A.add (commPairing ω x y) (commPairing ω x z) := by
  rw [commPairing_skew G A ω (G.add y z) x, commPairing_add_left G A ω y z x,
      ab_neg_add, ← commPairing_skew G A ω y x, ← commPairing_skew G A ω z x]

private theorem commPairing_zero_left (G A : AbGrp) (ω : Cocycle2 G.toGrp A) (y : G.Carrier) :
    commPairing ω G.zero y = A.zero := by
  have h := commPairing_add_left G A ω G.zero G.zero y
  rw [G.zero_add] at h
  have h' : A.add (commPairing ω G.zero y) A.zero =
            A.add (commPairing ω G.zero y) (commPairing ω G.zero y) := by
    rw [A.add_zero]
    exact h
  exact (ab_add_left_cancel A h').symm

private theorem commPairing_zero_right (G A : AbGrp) (ω : Cocycle2 G.toGrp A) (x : G.Carrier) :
    commPairing ω x G.zero = A.zero := by
  rw [commPairing_skew G A ω G.zero x, commPairing_zero_left, ab_neg_zero]

private theorem commPairing_nsmul_left (G A : AbGrp) (ω : Cocycle2 G.toGrp A)
    (x y : G.Carrier) : ∀ n, commPairing ω (G.nsmul n x) y = A.nsmul n (commPairing ω x y)
  | 0 => commPairing_zero_left G A ω y
  | n + 1 => by
    rw [AbGrp.nsmul, AbGrp.nsmul, commPairing_add_left, commPairing_nsmul_left G A ω x y n]

private theorem commPairing_nsmul_right (G A : AbGrp) (ω : Cocycle2 G.toGrp A)
    (x y : G.Carrier) : ∀ n, commPairing ω x (G.nsmul n y) = A.nsmul n (commPairing ω x y)
  | 0 => commPairing_zero_right G A ω x
  | n + 1 => by
    rw [AbGrp.nsmul, AbGrp.nsmul, commPairing_add_right, commPairing_nsmul_right G A ω x y n]

private theorem commPairing_cohomEq (G A : AbGrp) {ω₁ ω₂ : Cocycle2 G.toGrp A}
    (h : CohomEq2 G.toGrp A ω₁ ω₂) (x y : G.Carrier) :
    commPairing ω₁ x y = commPairing ω₂ x y := by
  obtain ⟨f, hf⟩ := h
  have hxy := hf x y
  have hyx := hf y x
  have hsym : A.add (ω₁.fn x y) (A.neg (ω₂.fn x y)) = A.add (ω₁.fn y x) (A.neg (ω₂.fn y x)) := by
    rw [hxy, hyx]
    change A.add (A.add (f y) (A.neg (f (G.add x y)))) (f x) =
           A.add (A.add (f x) (A.neg (f (G.add y x)))) (f y)
    rw [G.add_comm y x, ab_add_right_comm A (f y), ab_add_right_comm A (f x),
        A.add_comm (f y) (f x)]
  unfold commPairing
  rw [ab_sub_eq_sub_iff] at hsym ⊢
  rw [A.add_comm (ω₁.fn y x) (ω₂.fn x y)] at hsym
  exact hsym

private def zeroCocycle2 (G : Grp) (A : AbGrp) : Cocycle2 G A where
  fn _ _ := A.zero
  cocycle _ _ _ := rfl

private theorem commPairing_of_coboundary (G A : AbGrp) {ω : Cocycle2 G.toGrp A}
    (h : IsCoboundary2 G.toGrp A ω) (x y : G.Carrier) :
    commPairing ω x y = A.zero := by
  have hcoh : CohomEq2 G.toGrp A ω (zeroCocycle2 G.toGrp A) := by
    obtain ⟨f, hf⟩ := h
    exact ⟨f, fun a b => by simp only [zeroCocycle2, ab_neg_zero, A.add_zero]; exact hf a b⟩
  rw [commPairing_cohomEq G A hcoh x y]
  exact A.add_neg A.zero

private def prodAb (G H : AbGrp) : AbGrp where
  Carrier := G.Carrier × H.Carrier
  add p q := (G.add p.1 q.1, H.add p.2 q.2)
  zero := (G.zero, H.zero)
  neg p := (G.neg p.1, H.neg p.2)
  add_assoc a b c := Prod.ext (G.add_assoc a.1 b.1 c.1) (H.add_assoc a.2 b.2 c.2)
  add_comm a b := Prod.ext (G.add_comm a.1 b.1) (H.add_comm a.2 b.2)
  zero_add a := Prod.ext (G.zero_add a.1) (H.zero_add a.2)
  add_zero a := Prod.ext (G.add_zero a.1) (H.add_zero a.2)
  neg_add a := Prod.ext (G.neg_add a.1) (H.neg_add a.2)
  add_neg a := Prod.ext (G.add_neg a.1) (H.add_neg a.2)

private def znSqAb (n : Nat) (hn : 0 < n) : AbGrp :=
  prodAb (zModAb n hn) (zModAb n hn)

private theorem znSqAb_toGrp (n : Nat) (hn : 0 < n) :
    (znSqAb n hn).toGrp = znSqGrp n hn := rfl

private def e00 : Z2xZ2.Carrier := (⟨0, by decide⟩, ⟨0, by decide⟩)
private def e10 : Z2xZ2.Carrier := (⟨1, by decide⟩, ⟨0, by decide⟩)
private def e01 : Z2xZ2.Carrier := (⟨0, by decide⟩, ⟨1, by decide⟩)
private def e11 : Z2xZ2.Carrier := (⟨1, by decide⟩, ⟨1, by decide⟩)

private theorem z2xZ2_cases (x : Z2xZ2.Carrier) :
    x = e00 ∨ x = e10 ∨ x = e01 ∨ x = e11 := by
  rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  match a, b with
  | 0, 0 => exact Or.inl rfl
  | 1, 0 => exact Or.inr (Or.inl rfl)
  | 0, 1 => exact Or.inr (Or.inr (Or.inl rfl))
  | 1, 1 => exact Or.inr (Or.inr (Or.inr rfl))
  | a + 2, _ => exact absurd ha (Nat.not_lt.mpr (Nat.le_add_left 2 a))
  | _, b + 2 => exact absurd hb (Nat.not_lt.mpr (Nat.le_add_left 2 b))

private theorem isCoboundary_z2xZ2_iff (A : AbGrp) (hdiv : IsDivisible2 A)
    (ω : Cocycle2 Z2xZ2 A) :
    IsCoboundary2 Z2xZ2 A ω ↔
      commPairing ω (znGen1 2 (by decide)) (znGen2 2 (by decide)) = A.zero := by
  let G2 : AbGrp := znSqAb 2 (by decide)
  constructor
  · intro hcob
    exact commPairing_of_coboundary G2 A hcob e10 e01
  · intro hbeta
    have hcommAll : ∀ x y : Z2xZ2.Carrier, ω.fn x y = ω.fn y x := by
      have h00 : ∀ y, commPairing ω e00 y = A.zero := commPairing_zero_left G2 A ω
      have h10_01 : commPairing ω e10 e01 = A.zero := hbeta
      have h01_10 : commPairing ω e01 e10 = A.zero := by
        have hsk : commPairing ω e01 e10 = A.neg (commPairing ω e10 e01) := commPairing_skew G2 A ω e10 e01
        rw [hsk, h10_01, ab_neg_zero]
      have hself : ∀ a, commPairing ω a a = A.zero := commPairing_self G2 A ω
      have h0r : ∀ a, commPairing ω a e00 = A.zero := commPairing_zero_right G2 A ω
      have h11_r : ∀ a, commPairing ω a e11 = A.add (commPairing ω a e10) (commPairing ω a e01) :=
        fun a => commPairing_add_right G2 A ω a e10 e01
      have h11_l : ∀ b, commPairing ω e11 b = A.add (commPairing ω e10 b) (commPairing ω e01 b) :=
        fun b => commPairing_add_left G2 A ω e10 e01 b
      have hpair : ∀ x y : Z2xZ2.Carrier, commPairing ω x y = A.zero := by
        intro x y
        rcases z2xZ2_cases x with rfl | rfl | rfl | rfl
        · exact h00 y
        · rcases z2xZ2_cases y with rfl | rfl | rfl | rfl
          · exact h0r e10
          · exact hself e10
          · exact h10_01
          · rw [h11_r e10, hself e10, h10_01, A.zero_add]
        · rcases z2xZ2_cases y with rfl | rfl | rfl | rfl
          · exact h0r e01
          · exact h01_10
          · exact hself e01
          · rw [h11_r e01, h01_10, hself e01, A.zero_add]
        · rw [h11_l y]
          rcases z2xZ2_cases y with rfl | rfl | rfl | rfl
          · rw [h0r e10, h0r e01, A.zero_add]
          · rw [hself e10, h01_10, A.zero_add]
          · rw [h10_01, hself e01, A.zero_add]
          · rw [h11_r e10, h11_r e01, hself e10, h10_01, h01_10, hself e01,
                A.zero_add, A.zero_add]
      intro x y
      exact (ab_sub_eq_zero_iff A (ω.fn x y) (ω.fn y x)).mp (hpair x y)
    let c0 := ω.fn e00 e00
    have h0_left : ∀ x : Z2xZ2.Carrier, ω.fn e00 x = c0 := by
      intro x
      have hc := ω.cocycle e00 e00 x
      have h1 : Z2xZ2.mul e00 x = x := Z2xZ2.one_mul x
      rw [h1] at hc
      exact (ab_add_right_cancel A hc).symm
    have h0_right : ∀ x : Z2xZ2.Carrier, ω.fn x e00 = c0 := by
      intro x
      rw [hcommAll x e00, h0_left x]
    obtain ⟨a1, ha1⟩ := hdiv (A.add (ω.fn e10 e10) c0)
    obtain ⟨a2, ha2⟩ := hdiv (A.add (ω.fn e01 e01) c0)
    let a11 := A.add (A.add a1 a2) (A.neg (ω.fn e10 e01))
    let f : Z2xZ2.Carrier → A.Carrier := fun p =>
      match p.1.val, p.2.val with
      | 0, 0 => c0
      | 1, 0 => a1
      | 0, 1 => a2
      | _, _ => a11
    have h10_11 : ω.fn e10 e11 = A.add (A.add (ω.fn e10 e10) c0) (A.neg (ω.fn e10 e01)) := by
      have hc := ω.cocycle e10 e10 e01
      change A.add (ω.fn e10 e10) (ω.fn e00 e01) = A.add (ω.fn e10 e01) (ω.fn e10 e11) at hc
      rw [h0_left e01] at hc
      apply ab_add_left_cancel A (a := ω.fn e10 e01)
      rw [← hc, A.add_comm (ω.fn e10 e01), A.add_assoc, A.neg_add, A.add_zero]
    have h01_11 : ω.fn e01 e11 = A.add (A.add (ω.fn e01 e01) c0) (A.neg (ω.fn e10 e01)) := by
      have hc := ω.cocycle e01 e01 e10
      change A.add (ω.fn e01 e01) (ω.fn e00 e10) = A.add (ω.fn e01 e10) (ω.fn e01 e11) at hc
      rw [h0_left e10, hcommAll e01 e10] at hc
      apply ab_add_left_cancel A (a := ω.fn e10 e01)
      rw [← hc, A.add_comm (ω.fn e10 e01), A.add_assoc, A.neg_add, A.add_zero]
    have h11_11 : ω.fn e11 e11 = A.add (A.add a11 (A.neg c0)) a11 := by
      have hc := ω.cocycle e10 e01 e11
      change A.add (ω.fn e10 e01) (ω.fn e11 e11) = A.add (ω.fn e01 e11) (ω.fn e10 e10) at hc
      apply ab_add_left_cancel A (a := ω.fn e10 e01)
      rw [hc, h01_11]
      apply ab_add_right_cancel A (c := c0)
      rw [A.add_assoc (ω.fn e10 e01)]
      calc
        A.add (A.add (A.add (A.add (ω.fn e01 e01) c0) (A.neg (ω.fn e10 e01))) (ω.fn e10 e10)) c0
          = A.add (A.add (A.add (ω.fn e10 e10) c0) (A.add (ω.fn e01 e01) c0))
                  (A.neg (ω.fn e10 e01)) := by
            rw [ab_add_right_comm A (A.add (ω.fn e01 e01) c0) (A.neg (ω.fn e10 e01)) (ω.fn e10 e10),
                ab_add_right_comm A (A.add (A.add (ω.fn e01 e01) c0) (ω.fn e10 e10)) (A.neg (ω.fn e10 e01)) c0,
                A.add_assoc (A.add (ω.fn e01 e01) c0) (ω.fn e10 e10) c0,
                A.add_comm (A.add (ω.fn e01 e01) c0) (A.add (ω.fn e10 e10) c0)]
        _ = A.add (A.add (A.add a1 a1) (A.add a2 a2)) (A.neg (ω.fn e10 e01)) := by
            rw [← ha1, ← ha2]
        _ = A.add (ω.fn e10 e01) (A.add (A.add (A.add a11 (A.neg c0)) a11) c0) := by
            have hc0 : A.add (A.add (A.add a11 (A.neg c0)) a11) c0 = A.add a11 a11 := by
              rw [ab_add_right_comm A (A.add a11 (A.neg c0)) a11 c0,
                  A.add_assoc a11 (A.neg c0) c0, A.neg_add, A.add_zero]
            have hwa : A.add (ω.fn e10 e01) a11 = A.add a1 a2 := by
              dsimp only [a11]
              rw [A.add_comm (ω.fn e10 e01), A.add_assoc, A.neg_add, A.add_zero]
            have hsum : A.add (A.add a1 a2) (A.add a1 a2) =
                        A.add (A.add a1 a1) (A.add a2 a2) := by
              rw [A.add_assoc a1 a2, ab_add_left_comm A a2 a1 a2, ← A.add_assoc a1 a1]
            rw [hc0, ← A.add_assoc (ω.fn e10 e01) a11 a11, hwa]
            dsimp only [a11]
            rw [← A.add_assoc (A.add a1 a2) (A.add a1 a2), hsum]
    refine ⟨f, ?_⟩
    have hcob_sym : ∀ x y,
        A.add (A.add (f y) (A.neg (f (Z2xZ2.mul x y)))) (f x) =
        A.add (A.add (f x) (A.neg (f (Z2xZ2.mul y x)))) (f y) := by
      intro x y
      change A.add (A.add (f y) (A.neg (f (G2.add x y)))) (f x) =
             A.add (A.add (f x) (A.neg (f (G2.add y x)))) (f y)
      rw [G2.add_comm y x, ab_add_right_comm A (f y), ab_add_right_comm A (f x),
          A.add_comm (f y) (f x)]
    have h_e10_e10 : ω.fn e10 e10 = A.add (A.add a1 (A.neg c0)) a1 := by
      apply ab_add_right_cancel A (c := c0)
      rw [← ha1, A.add_assoc, A.add_comm a1 c0, ← A.add_assoc, A.add_assoc a1 (A.neg c0) c0,
          A.neg_add, A.add_zero]
    have h_e01_e01 : ω.fn e01 e01 = A.add (A.add a2 (A.neg c0)) a2 := by
      apply ab_add_right_cancel A (c := c0)
      rw [← ha2, A.add_assoc, A.add_comm a2 c0, ← A.add_assoc, A.add_assoc a2 (A.neg c0) c0,
          A.neg_add, A.add_zero]
    have h_e10_e01 : ω.fn e10 e01 = A.add (A.add a2 (A.neg a11)) a1 := by
      dsimp only [a11]
      rw [ab_neg_add, ab_neg_add, ab_neg_neg, A.add_comm (A.neg a1) (A.neg a2),
          A.add_assoc (A.neg a2), ← A.add_assoc a2 (A.neg a2), A.add_neg, A.zero_add,
          A.add_assoc (A.neg a1), A.add_comm (ω.fn e10 e01) a1, ← A.add_assoc (A.neg a1),
          A.neg_add, A.zero_add]
    have h_e10_e11 : ω.fn e10 e11 = A.add (A.add a11 (A.neg a2)) a1 := by
      rw [h10_11, ← ha1]
      dsimp only [a11]
      rw [A.add_assoc (A.add a1 a2), A.add_comm (A.neg (ω.fn e10 e01)) (A.neg a2),
          ← A.add_assoc (A.add a1 a2), A.add_assoc a1 a2 (A.neg a2), A.add_neg, A.add_zero,
          ab_add_right_comm A a1 (A.neg (ω.fn e10 e01)) a1]
    have h_e01_e11 : ω.fn e01 e11 = A.add (A.add a11 (A.neg a1)) a2 := by
      rw [h01_11, ← ha2]
      dsimp only [a11]
      rw [A.add_assoc (A.add a1 a2), A.add_comm (A.neg (ω.fn e10 e01)) (A.neg a1),
          ← A.add_assoc (A.add a1 a2), A.add_comm a1 a2,
          A.add_assoc a2 a1 (A.neg a1), A.add_neg, A.add_zero,
          ab_add_right_comm A a2 (A.neg (ω.fn e10 e01)) a2]
    intro x y
    rcases z2xZ2_cases x with rfl | rfl | rfl | rfl
    · change ω.fn e00 y = A.add (A.add (f y) (A.neg (f (Z2xZ2.mul Z2xZ2.one y)))) c0
      rw [h0_left y, Z2xZ2.one_mul, A.add_neg, A.zero_add]
    · rcases z2xZ2_cases y with rfl | rfl | rfl | rfl
      · change ω.fn e10 e00 = A.add (A.add c0 (A.neg a1)) a1
        rw [h0_right e10, A.add_assoc, A.neg_add, A.add_zero]
      · exact h_e10_e10
      · exact h_e10_e01
      · exact h_e10_e11
    · rcases z2xZ2_cases y with rfl | rfl | rfl | rfl
      · change ω.fn e01 e00 = A.add (A.add c0 (A.neg a2)) a2
        rw [h0_right e01, A.add_assoc, A.neg_add, A.add_zero]
      · rw [hcommAll e01 e10, hcob_sym e01 e10]; exact h_e10_e01
      · exact h_e01_e01
      · exact h_e01_e11
    · rcases z2xZ2_cases y with rfl | rfl | rfl | rfl
      · change ω.fn e11 e00 = A.add (A.add c0 (A.neg a11)) a11
        rw [h0_right e11, A.add_assoc, A.neg_add, A.add_zero]
      · rw [hcommAll e11 e10, hcob_sym e11 e10]; exact h_e10_e11
      · rw [hcommAll e11 e01, hcob_sym e11 e01]; exact h_e01_e11
      · exact h11_11

/-! ### 2. Part 2: Obstruction / Vanishing Criterion -/

private theorem grpHom_npow {G H : Grp} (ι : GrpHom G H) (x : G.Carrier) :
    ∀ n, ι.fn (G.npow n x) = H.npow n (ι.fn x)
  | 0 => ι.map_one
  | n + 1 => by rw [Grp.npow, Grp.npow, ι.map_mul, grpHom_npow ι x n]

private theorem ab_toGrp_npow (G : AbGrp) (x : G.Carrier) :
    ∀ n, G.toGrp.npow n x = G.nsmul n x
  | 0 => rfl
  | n + 1 => by
    change G.add (G.toGrp.npow n x) x = G.add (G.nsmul n x) x
    rw [ab_toGrp_npow G x n]

private theorem zMod_nsmul_val (n : Nat) (hn : 0 < n) (a : Fin n) :
    ∀ k, ((zModAb n hn).nsmul k a).val = (k * a.val) % n
  | 0 => by simp [AbGrp.nsmul, zModAb]
  | k + 1 => by
    change (((zModAb n hn).nsmul k a).val + a.val) % n = ((k + 1) * a.val) % n
    rw [zMod_nsmul_val n hn a k, Nat.mod_add_mod, Nat.succ_mul]

private theorem znSq_npow_self (n : Nat) (hn : 0 < n) (x : (znSqGrp n hn).Carrier) :
    (znSqGrp n hn).npow n x = (znSqGrp n hn).one := by
  have h1 : ∀ k, (znSqGrp n hn).npow k x =
      ((zModAb n hn).nsmul k x.1, (zModAb n hn).nsmul k x.2) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (znSqGrp n hn).mul ((znSqGrp n hn).npow k x) x = _
      rw [ih]
      rfl
  rw [h1 n]
  apply Prod.ext
  · apply Fin.ext
    rw [zMod_nsmul_val n hn x.1 n, Nat.mul_mod_right]
    rfl
  · apply Fin.ext
    rw [zMod_nsmul_val n hn x.2 n, Nat.mul_mod_right]
    rfl

private theorem part2_obstruction (G A : AbGrp) (n : Nat) (hn : 1 < n)
    (ι : GrpHom (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)) G.toGrp)
    (hdiv : (∃ g, G.nsmul n g = ι.fn (znGen1 n hn)) ∨
            (∃ g, G.nsmul n g = ι.fn (znGen2 n hn)))
    (ω : Cocycle2 G.toGrp A) :
    commPairing (resCocycle2 ι ω) (znGen1 n hn) (znGen2 n hn) = A.zero := by
  have hkill : ∀ x, G.nsmul n (ι.fn x) = G.zero := by
    intro x
    rw [← ab_toGrp_npow G (ι.fn x) n, ← grpHom_npow ι x n,
        znSq_npow_self n (Nat.lt_trans Nat.zero_lt_one hn) x, ι.map_one]
    rfl
  change commPairing ω (ι.fn (znGen1 n hn)) (ι.fn (znGen2 n hn)) = A.zero
  rcases hdiv with ⟨g, hg⟩ | ⟨g, hg⟩
  · rw [← hg, commPairing_nsmul_left G A ω g (ι.fn (znGen2 n hn)) n,
        ← commPairing_nsmul_right G A ω g (ι.fn (znGen2 n hn)) n,
        hkill (znGen2 n hn), commPairing_zero_right G A ω g]
  · rw [← hg, commPairing_nsmul_right G A ω (ι.fn (znGen1 n hn)) g n,
        ← commPairing_nsmul_left G A ω (ι.fn (znGen1 n hn)) g n,
        hkill (znGen1 n hn), commPairing_zero_left G A ω g]

private theorem part2_z2_zero (G A : AbGrp) (ι : GrpHom Z2xZ2 G.toGrp)
    (hdivA : IsDivisible2 A)
    (hdivG : (∃ g, G.add g g = ι.fn (znGen1 2 (by decide))) ∨
             (∃ g, G.add g g = ι.fn (znGen2 2 (by decide))))
    (ω : Cocycle2 G.toGrp A) :
    IsCoboundary2 Z2xZ2 A (resCocycle2 ι ω) := by
  rw [isCoboundary_z2xZ2_iff A hdivA]
  apply part2_obstruction G A 2 (by decide) ι _ ω
  have h2 : ∀ g : G.Carrier, G.nsmul 2 g = G.add g g := by
    intro g
    simp [AbGrp.nsmul, G.zero_add]
  rcases hdivG with ⟨g, hg⟩ | ⟨g, hg⟩
  · exact Or.inl ⟨g, by rw [h2]; exact hg⟩
  · exact Or.inr ⟨g, by rw [h2]; exact hg⟩

/-! ### 3. Part 3: Retraction / Direct-Factor Non-Vanishing Criterion -/

private def stdCocycle2 (n : Nat) (hn : 0 < n) (A : AbGrp) (a : A.Carrier)
    (ha : A.nsmul n a = A.zero) : Cocycle2 (znSqGrp n hn) A where
  fn x y := A.nsmul (x.1.val * y.2.val) a
  cocycle x y z := by
    rw [← ab_nsmul_add, ← ab_nsmul_add]
    rw [← ab_nsmul_mod A ha, ← ab_nsmul_mod A ha (y.1.val * z.2.val + _)]
    congr 1
    change (x.1.val * y.2.val + (x.1.val + y.1.val) % n * z.2.val) % n =
           (y.1.val * z.2.val + x.1.val * ((y.2.val + z.2.val) % n)) % n
    rw [Nat.add_mod, Nat.mul_mod ((x.1.val + y.1.val) % n), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [Nat.add_mod (y.1.val * z.2.val), Nat.mul_mod x.1.val ((y.2.val + z.2.val) % n),
        Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [Nat.add_mul, Nat.mul_add]; congr 1; ac_rfl

private theorem stdCocycle2_not_coboundary (n : Nat) (hn : 1 < n) (A : AbGrp)
    (a : A.Carrier) (hne : a ≠ A.zero) (ha : A.nsmul n a = A.zero) :
    ¬ IsCoboundary2 (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)) A
        (stdCocycle2 n (Nat.lt_trans Nat.zero_lt_one hn) A a ha) := by
  intro hcob
  have hn0 : 0 < n := Nat.lt_trans Nat.zero_lt_one hn
  have hzero := commPairing_of_coboundary (znSqAb n hn0) A hcob (znGen1 n hn) (znGen2 n hn)
  change A.add (A.nsmul (1 * 1) a) (A.neg (A.nsmul (0 * 0) a)) = A.zero at hzero
  simp only [AbGrp.nsmul, A.zero_add, ab_neg_zero, A.add_zero] at hzero
  exact hne hzero

private theorem part3_retraction (G : Grp) (A : AbGrp) (n : Nat) (hn : 1 < n)
    (ι : GrpHom (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)) G)
    (r : GrpHom G (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)))
    (hret : ∀ x, r.fn (ι.fn x) = x)
    (htor : ∃ a : A.Carrier, a ≠ A.zero ∧ A.nsmul n a = A.zero) :
    ∃ ω : Cocycle2 G A,
      ¬ IsCoboundary2 (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)) A (resCocycle2 ι ω) := by
  obtain ⟨a, hne, ha⟩ := htor
  let hn0 := Nat.lt_trans Nat.zero_lt_one hn
  let ω₀ := stdCocycle2 n hn0 A a ha
  refine ⟨resCocycle2 r ω₀, ?_⟩
  intro hcob
  apply stdCocycle2_not_coboundary n hn A a hne ha
  obtain ⟨f, hf⟩ := hcob
  refine ⟨f, fun x y => ?_⟩
  have hxy := hf x y
  change ω₀.fn (r.fn (ι.fn x)) (r.fn (ι.fn y)) = _ at hxy
  rw [hret x, hret y] at hxy
  exact hxy

/-! ### 4. Part 4: Concrete Witnesses (`dyadicCircle`, `Z₄ × Z₄`, `Z₂ × Z₂ × Z₂`) -/

private theorem dyadic_isDivisible2 : IsDivisible2 dyadicCircle := by
  intro a
  induction a using Quot.ind with
  | _ p =>
    refine ⟨Quot.mk dyadicRel (p.1, p.2 + 1), ?_⟩
    apply Quot.sound
    refine ⟨0, ?_⟩
    rw [Int.zero_mul]
    change (p.1 * (2 : Int) ^ (p.2 + 1) + p.1 * (2 : Int) ^ (p.2 + 1)) * (2 : Int) ^ p.2 -
           p.1 * (2 : Int) ^ (p.2 + 1 + (p.2 + 1)) = 0
    have hpow : (2 : Int) ^ (p.2 + 1 + (p.2 + 1)) =
        (2 : Int) * (2 : Int) ^ (p.2 + 1) * (2 : Int) ^ p.2 := by
      rw [Int.pow_add (2 : Int) (p.2 + 1) (p.2 + 1), Int.pow_succ (2 : Int) p.2]
      ac_rfl
    have h1 : (p.1 * (2 : Int) ^ (p.2 + 1) + p.1 * (2 : Int) ^ (p.2 + 1)) * (2 : Int) ^ p.2 =
              p.1 * ((2 : Int) * (2 : Int) ^ (p.2 + 1) * (2 : Int) ^ p.2) := by
      rw [← Int.two_mul]
      ac_rfl
    rw [hpow, h1, Int.sub_self]

private def dyadicIsZero : DyadicCircle → Prop :=
  Quot.lift (fun p => ∃ c : Int, p.1 = c * (2 : Int) ^ p.2) (by
    intro p q ⟨d, hd⟩
    apply propext
    have hpos : ∀ k : Nat, (2 : Int) ^ k ≠ 0 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Int.pow_succ]
        exact Int.mul_ne_zero ih (by decide)
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c - d, ?_⟩
      apply Int.eq_of_mul_eq_mul_right (hpos p.2)
      have hsub : q.1 * (2 : Int) ^ p.2 =
          p.1 * (2 : Int) ^ q.2 - d * ((2 : Int) ^ p.2 * (2 : Int) ^ q.2) := by
        rw [← Int.pow_add (2 : Int) p.2 q.2, ← hd]; omega
      rw [hsub, hc, Int.sub_mul, Int.sub_mul]
      have t1 : c * (2 : Int) ^ p.2 * (2 : Int) ^ q.2 =
                c * (2 : Int) ^ q.2 * (2 : Int) ^ p.2 := by ac_rfl
      have t2 : d * ((2 : Int) ^ p.2 * (2 : Int) ^ q.2) =
                d * (2 : Int) ^ q.2 * (2 : Int) ^ p.2 := by ac_rfl
      rw [t1, t2]
    · rintro ⟨c, hc⟩
      refine ⟨c + d, ?_⟩
      apply Int.eq_of_mul_eq_mul_right (hpos q.2)
      have hadd : p.1 * (2 : Int) ^ q.2 =
          q.1 * (2 : Int) ^ p.2 + d * ((2 : Int) ^ p.2 * (2 : Int) ^ q.2) := by
        rw [← Int.pow_add (2 : Int) p.2 q.2, ← hd]; omega
      rw [hadd, hc, Int.add_mul, Int.add_mul]
      have t1 : c * (2 : Int) ^ q.2 * (2 : Int) ^ p.2 =
                c * (2 : Int) ^ p.2 * (2 : Int) ^ q.2 := by ac_rfl
      have t2 : d * ((2 : Int) ^ p.2 * (2 : Int) ^ q.2) =
                d * (2 : Int) ^ p.2 * (2 : Int) ^ q.2 := by ac_rfl
      rw [t1, t2])

private theorem dyadic_half1 :
    let a := Quot.mk dyadicRel (1, 1)
    a ≠ dyadicCircle.zero ∧ dyadicCircle.add a a = dyadicCircle.zero := by
  refine ⟨?_, ?_⟩
  · intro h
    have hz : dyadicIsZero (Quot.mk dyadicRel (1, 1)) := by
      rw [h]
      exact ⟨0, rfl⟩
    obtain ⟨c, hc⟩ := hz
    have hm := congrArg (· % (2 : Int)) hc
    simp at hm
  · apply Quot.sound
    refine ⟨1, ?_⟩
    decide

private theorem dyadic_quarter1 :
    let a := Quot.mk dyadicRel (1, 2)
    a ≠ dyadicCircle.zero ∧ dyadicCircle.nsmul 4 a = dyadicCircle.zero := by
  refine ⟨?_, ?_⟩
  · intro h
    have hz : dyadicIsZero (Quot.mk dyadicRel (1, 2)) := by
      rw [h]
      exact ⟨0, rfl⟩
    obtain ⟨c, hc⟩ := hz
    have hm := congrArg (· % (4 : Int)) hc
    simp at hm
  · apply Quot.sound
    refine ⟨1, ?_⟩
    decide

private theorem z4_order2_even (x : Fin 4) (hx : (x.val + x.val) % 4 = 0) :
    ∃ y : Fin 4, (y.val + y.val) % 4 = x.val := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact ⟨⟨0, by decide⟩, rfl⟩
  | 1 => dsimp at hx; omega
  | 2 => exact ⟨⟨1, by decide⟩, rfl⟩
  | 3 => dsimp at hx; omega
  | n + 4 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 4 n))

private theorem part4_witnesses :
    IsDivisible2 dyadicCircle ∧
    (∃ a : dyadicCircle.Carrier, a ≠ dyadicCircle.zero ∧ dyadicCircle.add a a = dyadicCircle.zero) ∧
    (∃ ω : Cocycle2 Z4xZ4 dyadicCircle, ¬ IsCoboundary2 Z4xZ4 dyadicCircle ω) ∧
    (∀ (ι : GrpHom Z2xZ2 Z4xZ4) (ω : Cocycle2 Z4xZ4 dyadicCircle),
      IsCoboundary2 Z2xZ2 dyadicCircle (resCocycle2 ι ω)) ∧
    (∃ (ι : GrpHom Z2xZ2 Z2xZ2xZ2) (ω : Cocycle2 Z2xZ2xZ2 dyadicCircle),
      (∀ x y, ι.fn x = ι.fn y → x = y) ∧
      (∃ g : Z2xZ2xZ2.Carrier, ∀ x, ι.fn x ≠ g) ∧
      ¬ IsCoboundary2 Z2xZ2 dyadicCircle (resCocycle2 ι ω)) := by
  refine ⟨dyadic_isDivisible2, ⟨Quot.mk dyadicRel (1, 1), dyadic_half1⟩, ?_, ?_, ?_⟩
  · obtain ⟨hne4, hord4⟩ := dyadic_quarter1
    exact ⟨stdCocycle2 4 (by decide) dyadicCircle (Quot.mk dyadicRel (1, 2)) hord4,
           stdCocycle2_not_coboundary 4 (by decide) dyadicCircle _ hne4 hord4⟩
  · intro ι ω
    let G4 : AbGrp := znSqAb 4 (by decide)
    apply part2_z2_zero G4 dyadicCircle ι dyadic_isDivisible2 _ ω
    left
    have hsq : Z4xZ4.mul (ι.fn e10) (ι.fn e10) = Z4xZ4.one := by
      rw [← ι.map_mul e10 e10]
      exact ι.map_one
    have h1 : ((ι.fn (znGen1 2 (by decide))).1.val + (ι.fn (znGen1 2 (by decide))).1.val) % 4 = 0 :=
      congrArg (fun p => p.1.val) hsq
    have h2 : ((ι.fn (znGen1 2 (by decide))).2.val + (ι.fn (znGen1 2 (by decide))).2.val) % 4 = 0 :=
      congrArg (fun p => p.2.val) hsq
    obtain ⟨g1, hg1⟩ := z4_order2_even _ h1
    obtain ⟨g2, hg2⟩ := z4_order2_even _ h2
    refine ⟨(g1, g2), ?_⟩
    exact Prod.ext (Fin.ext hg1) (Fin.ext hg2)
  · let ι : GrpHom Z2xZ2 Z2xZ2xZ2 :=
      { fn := fun x => (x, ⟨0, by decide⟩)
        map_mul := fun _ _ => rfl
        map_one := rfl
        map_inv := fun _ => by simp only [Z2xZ2xZ2, prodGrp, AbGrp.toGrp, zModAb] }
    let r : GrpHom Z2xZ2xZ2 Z2xZ2 :=
      { fn := fun p => p.1
        map_mul := fun _ _ => rfl
        map_one := rfl
        map_inv := fun _ => rfl }
    obtain ⟨hne2, hord2⟩ := dyadic_half1
    have hnsmul2 : dyadicCircle.nsmul 2 (Quot.mk dyadicRel (1, 1)) = dyadicCircle.zero := by
      calc dyadicCircle.nsmul 2 (Quot.mk dyadicRel (1, 1))
        _ = dyadicCircle.add (dyadicCircle.add dyadicCircle.zero (Quot.mk dyadicRel (1, 1))) (Quot.mk dyadicRel (1, 1)) := rfl
        _ = dyadicCircle.add (Quot.mk dyadicRel (1, 1)) (Quot.mk dyadicRel (1, 1)) := congrArg (fun t => dyadicCircle.add t _) (dyadicCircle.zero_add _)
        _ = dyadicCircle.zero := hord2
    obtain ⟨ω, hω⟩ := part3_retraction Z2xZ2xZ2 dyadicCircle 2 (by decide) ι r
      (fun _ => rfl) ⟨Quot.mk dyadicRel (1, 1), hne2, hnsmul2⟩
    refine ⟨ι, ω, ?_, ?_, hω⟩
    · intro x y h
      exact congrArg Prod.fst h
    · refine ⟨(e00, ⟨1, by decide⟩), fun x h => ?_⟩
      have h01 : (0 : Nat) = 1 := congrArg (fun p => p.2.val) h
      exact Nat.noConfusion h01

end OMA.P_mo_243922

theorem OMA.solution : type_of% @OMA.S_mo_243922.main :=
  ⟨fun G A ω _ _ =>
    ⟨OMA.P_mo_243922.commPairing_self G A ω,
     OMA.P_mo_243922.commPairing_add_left G A ω,
     OMA.P_mo_243922.commPairing_add_right G A ω,
     OMA.P_mo_243922.commPairing_cohomEq G A⟩,
   OMA.P_mo_243922.isCoboundary_z2xZ2_iff,
   OMA.P_mo_243922.part2_obstruction,
   OMA.P_mo_243922.part2_z2_zero,
   OMA.P_mo_243922.part3_retraction,
   OMA.P_mo_243922.part4_witnesses⟩
