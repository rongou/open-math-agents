import OMAStatements.S_mo_430264
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_430264

/-- The ring structure underlying a `QAlgOps` satisfying `IsQAlg`. -/
def ringOfOps {α : Type} (ops : QAlgOps α) (h : IsQAlg ops) : Ring α where
  add := ops.add
  zero := ops.zero
  neg := ops.neg
  mul := ops.mul
  one := ops.one
  sub := fun a b => ops.add a (ops.neg b)
  add_assoc := h.add_assoc
  zero_add := h.zero_add
  add_zero := fun a => by
    show ops.add a ops.zero = a
    rw [h.add_comm, h.zero_add]
  add_comm := h.add_comm
  mul_assoc := h.mul_assoc
  one_mul := h.one_mul
  mul_one := h.mul_one
  left_distrib := h.left_distrib
  right_distrib := h.right_distrib
  zero_mul := fun a => by
    show ops.mul ops.zero a = ops.zero
    have e : ops.mul ops.zero a = ops.add (ops.mul ops.zero a) (ops.mul ops.zero a) := by
      rw [← h.right_distrib, h.zero_add]
    have := congrArg (fun t => ops.add t (ops.neg (ops.mul ops.zero a))) e
    simp only [h.add_neg, h.add_assoc] at this
    rw [h.add_comm (ops.mul ops.zero a) ops.zero, h.zero_add] at this
    exact this.symm
  mul_zero := fun a => by
    show ops.mul a ops.zero = ops.zero
    have e : ops.mul a ops.zero = ops.add (ops.mul a ops.zero) (ops.mul a ops.zero) := by
      rw [← h.left_distrib, h.zero_add]
    have := congrArg (fun t => ops.add t (ops.neg (ops.mul a ops.zero))) e
    simp only [h.add_neg, h.add_assoc] at this
    rw [h.add_comm (ops.mul a ops.zero) ops.zero, h.zero_add] at this
    exact this.symm
  neg_add_cancel := fun a => by
    show ops.add (ops.neg a) a = ops.zero
    rw [h.add_comm, h.add_neg]
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := fun n x => Nat.rec ops.zero (fun _ acc => ops.add acc x) n
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun z x => match z with
    | Int.ofNat n => Nat.rec ops.zero (fun _ acc => ops.add acc x) n
    | Int.negSucc n => ops.neg (Nat.rec ops.zero (fun _ acc => ops.add acc x) (n + 1))
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  natCast := fun n => Nat.rec ops.zero (fun _ acc => ops.add acc ops.one) n
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  intCast := fun z => match z with
    | Int.ofNat n => Nat.rec ops.zero (fun _ acc => ops.add acc ops.one) n
    | Int.negSucc n => ops.neg (Nat.rec ops.zero (fun _ acc => ops.add acc ops.one) (n + 1))
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun _ => rfl
  npow := fun n x => Nat.rec ops.one (fun _ acc => ops.mul acc x) n
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl

/-- additive maps kill zero and negate negatives -/
theorem addmap_aux {α : Type} (ops : QAlgOps α) (h : IsQAlg ops) (f : α → ℚ)
    (hf : ∀ a b, f (ops.add a b) = f a + f b) :
    f ops.zero = 0 ∧ ∀ a, f (ops.neg a) = - f a := by
  have h0 : f ops.zero = 0 := by
    have := hf ops.zero ops.zero
    rw [h.zero_add] at this
    linarith
  refine ⟨h0, fun a => ?_⟩
  have := hf a (ops.neg a)
  rw [h.add_neg, h0] at this
  linarith


theorem tangent_aux {α : Type} (ops : QAlgOps α) (h : IsQAlg ops)
    (τ : α → α → α → Rat) (hτ : IsCyclic2Cocycle ops τ) (e x : α) (he : IsIdempotent ops e)
    (hx : ops.add (ops.mul e x) (ops.mul x e) = x) :
    τ x e e = 0 ∧ τ x e e + τ e x e + τ e e x = 0 := by
  obtain ⟨hadd1, -, -, -, -, -, hcyc, hb⟩ := hτ
  unfold IsIdempotent at he
  letI R : Ring α := ringOfOps ops h
  have e1 : ∀ a b : α, ops.add a b = a + b := fun _ _ => rfl
  have e2 : ∀ a b : α, ops.mul a b = a * b := fun _ _ => rfl
  rw [e2] at he
  rw [e1, e2, e2] at hx
  -- exe = 0
  have hexe : e * x * e = 0 := by
    have := congrArg (fun t => e * t) hx
    simp only [mul_add, ← mul_assoc, he] at this
    simpa using this
  have key : ∀ y : α, τ (y * e) e e = τ (e * y) e e := by
    intro y
    have := hb y e e e
    unfold hochschildB2 at this
    simp only [e2, he] at this
    linarith
  have split : ∀ y : α, e * y + y * e = y → τ y e e = 2 * τ (y * e) e e := by
    intro y hy
    have := hadd1 (e * y) (y * e) e e
    rw [e1, hy] at this
    rw [this, key]
    ring
  have hxe : τ (x * e) e e = 0 := by
    have h1 : e * (x * e) + x * e * e = x * e := by
      rw [← mul_assoc, hexe, mul_assoc, he]
      simp
    have := split (x * e) h1
    rw [mul_assoc, he] at this
    linarith
  have hx0 : τ x e e = 0 := by
    rw [split x hx, hxe]
    ring
  refine ⟨hx0, ?_⟩
  have c1 : τ e x e = τ e e x := hcyc e x e
  have c2 : τ e e x = τ x e e := hcyc e e x
  linarith

theorem mvn_aux {α : Type} (ops : QAlgOps α) (h : IsQAlg ops)
    (τ : α → α → α → Rat) (hτ : IsCyclic2Cocycle ops τ) (a b : α)
    (hab : ops.mul (ops.mul a b) a = a) (hba : ops.mul (ops.mul b a) b = b) :
    τ (ops.mul a b) (ops.mul a b) (ops.mul a b) =
      τ (ops.mul b a) (ops.mul b a) (ops.mul b a) := by
  obtain ⟨-, -, -, -, -, -, hcyc, hb⟩ := hτ
  letI R : Ring α := ringOfOps ops h
  have e2 : ∀ a b : α, ops.mul a b = a * b := fun _ _ => rfl
  simp only [e2] at hab hba ⊢
  have s1 : τ (a * b) (a * b) (a * b) = τ a b (a * b) := by
    have := hb a b (a * b) (a * b)
    unfold hochschildB2 at this
    simp only [e2] at this
    have q1 : b * (a * b) = b := by rw [← mul_assoc, hba]
    have q2 : a * b * (a * b) = a * b := by rw [← mul_assoc, hab]
    rw [q1, q2, hab] at this
    linarith
  have s2 : τ (b * a) (b * a) (b * a) = τ b a (b * a) := by
    have := hb b a (b * a) (b * a)
    unfold hochschildB2 at this
    simp only [e2] at this
    have q1 : a * (b * a) = a := by rw [← mul_assoc, hab]
    have q2 : b * a * (b * a) = b * a := by rw [← mul_assoc, hba]
    rw [q1, q2, hba] at this
    linarith
  have s3 := hb a b a b
  unfold hochschildB2 at s3
  simp only [e2] at s3
  have c1 : τ a b (a * b) = τ (a * b) a b := hcyc a b (a * b)
  have c2 : τ b a (b * a) = τ (b * a) b a := hcyc b a (b * a)
  have c3 : τ a (b * a) b = τ b a (b * a) := hcyc a (b * a) b
  rw [s1, s2]
  linarith

theorem sim_aux {α : Type} (ops : QAlgOps α) (h : IsQAlg ops)
    (τ : α → α → α → Rat) (hτ : IsCyclic2Cocycle ops τ) (e u v : α) (he : IsIdempotent ops e)
    (huv : ops.mul u v = ops.one) (hvu : ops.mul v u = ops.one) :
    τ (ops.mul (ops.mul u e) v) (ops.mul (ops.mul u e) v) (ops.mul (ops.mul u e) v) =
      τ e e e := by
  have hm := mvn_aux ops h τ hτ (ops.mul u e) (ops.mul e v)
  letI R : Ring α := ringOfOps ops h
  have e2 : ∀ a b : α, ops.mul a b = a * b := fun _ _ => rfl
  unfold IsIdempotent at he
  simp only [e2] at hm he huv hvu ⊢
  have hone : ops.one = (1 : α) := rfl
  rw [hone] at huv hvu
  have p1 : u * e * (e * v) = u * e * v := by
    simp only [mul_assoc]; rw [← mul_assoc e e, he]
  have p2 : e * v * (u * e) = e := by
    simp only [mul_assoc]; rw [← mul_assoc v u, hvu, one_mul, he]
  have p3 : u * e * (e * v) * (u * e) = u * e := by
    rw [p1]; simp only [mul_assoc]; rw [← mul_assoc v u, hvu, one_mul, he]
  have p4 : e * v * (u * e) * (e * v) = e * v := by
    rw [p2, ← mul_assoc, he]
  have := hm p3 p4
  rw [p1, p2] at this
  exact this

theorem norm_aux {α : Type} (ops : QAlgOps α) (h : IsQAlg ops)
    (τ : α → α → α → Rat) (hτ : IsCyclic2Cocycle ops τ) (hn : IsNormalized2Cocycle ops τ) :
    τ ops.zero ops.zero ops.zero = 0 ∧
    τ ops.one ops.one ops.one = 0 ∧
    (∀ e, IsIdempotent ops e →
      τ (ops.add ops.one (ops.neg e)) (ops.add ops.one (ops.neg e)) (ops.add ops.one (ops.neg e)) =
      -τ e e e) ∧
    (∀ e, IsIdempotent ops e → τ e e e ≠ 0 → e ≠ ops.zero ∧ e ≠ ops.one) := by
  obtain ⟨hadd1, -, hadd2, -, hadd3, -, hcyc, -⟩ := hτ
  unfold IsNormalized2Cocycle at hn
  have z1 : ∀ b c, τ ops.zero b c = 0 := fun b c =>
    (addmap_aux ops h (fun a => τ a b c) (fun x y => hadd1 x y b c)).1
  have n1 : ∀ a b c, τ (ops.neg a) b c = - τ a b c := fun a b c =>
    (addmap_aux ops h (fun a => τ a b c) (fun x y => hadd1 x y b c)).2 a
  have n2 : ∀ a b c, τ a (ops.neg b) c = - τ a b c := fun a b c =>
    (addmap_aux ops h (fun b => τ a b c) (fun x y => hadd2 a x y c)).2 b
  have n3 : ∀ a b c, τ a b (ops.neg c) = - τ a b c := fun a b c =>
    (addmap_aux ops h (fun c => τ a b c) (fun x y => hadd3 a b x y)).2 c
  have o2 : ∀ a c, τ a ops.one c = 0 := fun a c => by rw [hcyc, hcyc, hn]
  have o3 : ∀ a b, τ a b ops.one = 0 := fun a b => by rw [hcyc, hn]
  have t1 : τ ops.one ops.one ops.one = 0 := hn _ _
  refine ⟨z1 _ _, t1, ?_, ?_⟩
  · intro e _
    rw [hadd1, hn, n1, hadd2, o2, n2, hadd3, o3, n3]
    ring
  · intro e _ hne
    refine ⟨fun h0 => hne (by rw [h0]; exact z1 _ _), fun h1 => hne (by rw [h1]; exact t1)⟩

/-- The group structure of a `Grp`. -/
def groupOfGrp (G : Grp) : Group G.Carrier :=
  letI : Mul G.Carrier := ⟨G.mul⟩
  letI : One G.Carrier := ⟨G.one⟩
  letI : Inv G.Carrier := ⟨G.inv⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

theorem grp_aux (G : Grp) (eqDec : DecidableEq G.Carrier) (c : G.Carrier → G.Carrier → Rat)
    (hc : IsNormalizedGroup2Cocycle G c) :
    (∀ g₀ g₁ g₂, groupCyclic2Cocycle G eqDec c g₀ g₁ g₂ =
      groupCyclic2Cocycle G eqDec c g₂ g₀ g₁) ∧
    (∀ g₀ g₁ g₂ g₃,
      groupCyclic2Cocycle G eqDec c (G.mul g₀ g₁) g₂ g₃ -
      groupCyclic2Cocycle G eqDec c g₀ (G.mul g₁ g₂) g₃ +
      groupCyclic2Cocycle G eqDec c g₀ g₁ (G.mul g₂ g₃) -
      groupCyclic2Cocycle G eqDec c (G.mul g₃ g₀) g₁ g₂ = 0) ∧
    (∀ g₁ g₂, groupCyclic2Cocycle G eqDec c G.one g₁ g₂ = 0) := by
  obtain ⟨hcoc, hnorm⟩ := hc
  letI Gr : Group G.Carrier := groupOfGrp G
  have em : ∀ a b : G.Carrier, G.mul a b = a * b := fun _ _ => rfl
  have ei : ∀ a : G.Carrier, G.inv a = a⁻¹ := fun _ => rfl
  have eo : G.one = (1 : G.Carrier) := rfl
  simp only [em, ei, eo] at hcoc hnorm
  have hn' : ∀ g : G.Carrier, c g⁻¹ g = 0 := fun g => by
    have := hnorm g⁻¹
    rwa [inv_inv] at this
  unfold groupCyclic2Cocycle
  simp only [em, eo]
  refine ⟨?_, ?_, ?_⟩
  · intro g₀ g₁ g₂
    have iff : g₂ * g₀ * g₁ = 1 ↔ g₀ * g₁ * g₂ = 1 := by
      rw [mul_assoc, mul_eq_one_comm]
    by_cases hP : g₀ * g₁ * g₂ = 1
    · rw [if_pos hP, if_pos (iff.mpr hP)]
      have h01 : g₀ * g₁ = g₂⁻¹ := eq_inv_of_mul_eq_one_left hP
      have h12 : g₁ * g₂ = g₀⁻¹ := by
        rw [mul_assoc] at hP
        exact eq_inv_of_mul_eq_one_right hP
      have := hcoc g₀ g₁ g₂
      rw [h01, h12, hn', hnorm] at this
      linarith
    · rw [if_neg hP, if_neg (fun h' => hP (iff.mp h'))]
  · intro g₀ g₁ g₂ g₃
    have i1 : g₀ * g₁ * g₂ * g₃ = 1 ↔ g₀ * g₁ * g₂ * g₃ = 1 := Iff.rfl
    have i2 : g₀ * (g₁ * g₂) * g₃ = 1 ↔ g₀ * g₁ * g₂ * g₃ = 1 := by
      simp only [mul_assoc]
    have i3 : g₀ * g₁ * (g₂ * g₃) = 1 ↔ g₀ * g₁ * g₂ * g₃ = 1 := by
      simp only [mul_assoc]
    have i4 : g₃ * g₀ * g₁ * g₂ = 1 ↔ g₀ * g₁ * g₂ * g₃ = 1 := by
      rw [mul_assoc, mul_assoc, mul_eq_one_comm]
      simp only [mul_assoc]
    by_cases hP : g₀ * g₁ * g₂ * g₃ = 1
    · rw [if_pos hP, if_pos (i2.mpr hP), if_pos (i3.mpr hP), if_pos (i4.mpr hP)]
      have := hcoc g₁ g₂ g₃
      linarith
    · rw [if_neg hP, if_neg (fun h' => hP (i2.mp h')), if_neg (fun h' => hP (i3.mp h')),
        if_neg (fun h' => hP (i4.mp h'))]
      ring
  · intro g₁ g₂
    by_cases hP : 1 * g₁ * g₂ = 1
    · rw [if_pos hP]
      rw [one_mul] at hP
      rw [eq_inv_of_mul_eq_one_right hP]
      exact hnorm g₁
    · rw [if_neg hP]

theorem z2pow_aux (g : Int × Int) (n : Nat) :
    grpPow z2Grp g n = ((n : Int) * g.1, (n : Int) * g.2) := by
  induction n with
  | zero =>
    show ((0 : Int), (0 : Int)) = _
    simp
  | succ n ih =>
    show (g.1 + (grpPow z2Grp g n).1, g.2 + (grpPow z2Grp g n).2) = _
    rw [ih]
    ext <;> simp <;> ring

theorem z2_aux : IsTorsionFree z2Grp ∧
    IsNormalizedGroup2Cocycle z2Grp z2AreaCocycle ∧
    z2AreaCocycle (1, 0) (0, 1) = 1 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro g n hn hg
    have hg' : (((n : Int) * g.1, (n : Int) * g.2) : Int × Int) = ((0 : Int), (0 : Int)) :=
      (z2pow_aux g n).symm.trans hg
    have hn' : (n : Int) ≠ 0 := by exact_mod_cast hn
    have h1 : (n : Int) * g.1 = 0 := congrArg Prod.fst hg'
    have h2 : (n : Int) * g.2 = 0 := congrArg Prod.snd hg'
    show g = ((0 : Int), (0 : Int))
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hn') ((mul_eq_zero.mp h2).resolve_left hn')
  · intro g₁ g₂ g₃
    show z2AreaCocycle g₁ g₂ + z2AreaCocycle (g₁.1 + g₂.1, g₁.2 + g₂.2) g₃ =
      z2AreaCocycle g₁ (g₂.1 + g₃.1, g₂.2 + g₃.2) + z2AreaCocycle g₂ g₃
    unfold z2AreaCocycle
    push_cast
    ring
  · intro g
    show z2AreaCocycle g (-g.1, -g.2) = 0
    unfold z2AreaCocycle
    push_cast
    ring
  · unfold z2AreaCocycle
    norm_num

theorem mat2Entry_add {α : Type} (ops : QAlgOps α) (X Y : Mat2 α) (i j : Bool) :
    mat2Entry ((mat2Ops ops).add X Y) i j = ops.add (mat2Entry X i j) (mat2Entry Y i j) := by
  cases i <;> cases j <;> rfl

theorem mat2Entry_smul {α : Type} (ops : QAlgOps α) (r : ℚ) (X : Mat2 α) (i j : Bool) :
    mat2Entry ((mat2Ops ops).smul r X) i j = ops.smul r (mat2Entry X i j) := by
  cases i <;> cases j <;> rfl

theorem mat2Entry_mul {α : Type} (ops : QAlgOps α) (X Y : Mat2 α) (i j : Bool) :
    mat2Entry ((mat2Ops ops).mul X Y) i j =
      ops.add (ops.mul (mat2Entry X i false) (mat2Entry Y false j))
        (ops.mul (mat2Entry X i true) (mat2Entry Y true j)) := by
  cases i <;> cases j <;> rfl

theorem mat2Entry_one {α : Type} (ops : QAlgOps α) (i j : Bool) :
    mat2Entry (mat2Ops ops).one i j = if i = j then ops.one else ops.zero := by
  cases i <;> cases j <;> rfl

theorem mat2_ext {α : Type} (X Y : Mat2 α) (h : ∀ i j, mat2Entry X i j = mat2Entry Y i j) :
    X = Y := by
  cases X; cases Y
  have h1 := h false false
  have h2 := h false true
  have h3 := h true false
  have h4 := h true true
  simp only [mat2Entry] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem mat2_isQAlg {α : Type} (ops : QAlgOps α) (h : IsQAlg ops) : IsQAlg (mat2Ops ops) := by
  letI R : Ring α := ringOfOps ops h
  have e1 : ∀ a b : α, ops.add a b = a + b := fun _ _ => rfl
  have e2 : ∀ a b : α, ops.mul a b = a * b := fun _ _ => rfl
  have e3 : ∀ a : α, ops.neg a = -a := fun _ => rfl
  have e0 : ops.zero = (0 : α) := rfl
  have e4 : ops.one = (1 : α) := rfl
  constructor
  · intro a b c; apply mat2_ext; intro i j
    simp only [mat2Entry_add, e1]; abel
  · intro a b; apply mat2_ext; intro i j
    simp only [mat2Entry_add, e1]; abel
  · intro a; apply mat2_ext; intro i j
    rw [mat2Entry_add]; cases i <;> cases j <;> exact h.zero_add _
  · intro a; apply mat2_ext; intro i j
    rw [mat2Entry_add]; cases i <;> cases j <;> exact h.add_neg _
  · intro a b c; apply mat2_ext; intro i j
    simp only [mat2Entry_mul, e1, e2]
    simp only [mul_add, add_mul, mul_assoc]; abel
  · intro a; apply mat2_ext; intro i j
    simp only [mat2Entry_mul, mat2Entry_one, e1, e2]
    cases i <;> cases j <;> simp [e0, e4]
  · intro a; apply mat2_ext; intro i j
    simp only [mat2Entry_mul, mat2Entry_one, e1, e2]
    cases i <;> cases j <;> simp [e0, e4]
  · intro a b c; apply mat2_ext; intro i j
    simp only [mat2Entry_mul, mat2Entry_add, e1, e2]
    simp only [mul_add]; abel
  · intro a b c; apply mat2_ext; intro i j
    simp only [mat2Entry_mul, mat2Entry_add, e1, e2]
    simp only [add_mul]; abel
  · intro r a b; apply mat2_ext; intro i j
    simp only [mat2Entry_smul, mat2Entry_add]; exact h.smul_add _ _ _
  · intro r s a; apply mat2_ext; intro i j
    simp only [mat2Entry_smul, mat2Entry_add]; exact h.add_smul _ _ _
  · intro r s a; apply mat2_ext; intro i j
    simp only [mat2Entry_smul]; exact h.mul_smul _ _ _
  · intro a; apply mat2_ext; intro i j
    simp only [mat2Entry_smul]; exact h.one_smul _
  · intro r a b; apply mat2_ext; intro i j
    simp only [mat2Entry_smul, mat2Entry_mul]
    rw [h.smul_mul_left, h.smul_mul_left, h.smul_add]
  · intro r a b; apply mat2_ext; intro i j
    simp only [mat2Entry_smul, mat2Entry_mul]
    rw [h.smul_mul_right, h.smul_mul_right, h.smul_add]

theorem mat2_trace0 {α : Type} (ops : QAlgOps α) (τ₀ : α → ℚ)
    (hτ : IsHochschild0Cocycle ops τ₀) : IsHochschild0Cocycle (mat2Ops ops) (mat2Trace0 τ₀) := by
  obtain ⟨h1, h2, h3⟩ := hτ
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold mat2Trace0
    show τ₀ (ops.add a.a00 b.a00) + τ₀ (ops.add a.a11 b.a11) = _
    rw [h1, h1]; ring
  · intro r a
    unfold mat2Trace0
    show τ₀ (ops.smul r a.a00) + τ₀ (ops.smul r a.a11) = _
    rw [h2, h2]; ring
  · intro a b
    unfold mat2Trace0
    show τ₀ (ops.add (ops.mul a.a00 b.a00) (ops.mul a.a01 b.a10)) +
      τ₀ (ops.add (ops.mul a.a10 b.a01) (ops.mul a.a11 b.a11)) -
      (τ₀ (ops.add (ops.mul b.a00 a.a00) (ops.mul b.a01 a.a10)) +
      τ₀ (ops.add (ops.mul b.a10 a.a01) (ops.mul b.a11 a.a11))) = 0
    simp only [h1]
    have := h3 a.a00 b.a00
    have := h3 a.a01 b.a10
    have := h3 a.a10 b.a01
    have := h3 a.a11 b.a11
    linarith

theorem mat2_cyclic {α : Type} (ops : QAlgOps α) (h : IsQAlg ops) (τ : α → α → α → ℚ)
    (hτ : IsCyclic2Cocycle ops τ) : IsCyclic2Cocycle (mat2Ops ops) (mat2Cyclic2 τ) := by
  obtain ⟨ha1, hs1, ha2, hs2, ha3, hs3, hcyc, hb⟩ := hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ b c
    simp only [mat2Cyclic2, sumBool, mat2Entry_add, ha1]; ring
  · intro r a b c
    simp only [mat2Cyclic2, sumBool, mat2Entry_smul, hs1]; ring
  · intro a b₁ b₂ c
    simp only [mat2Cyclic2, sumBool, mat2Entry_add, ha2]; ring
  · intro r a b c
    simp only [mat2Cyclic2, sumBool, mat2Entry_smul, hs2]; ring
  · intro a b c₁ c₂
    simp only [mat2Cyclic2, sumBool, mat2Entry_add, ha3]; ring
  · intro r a b c
    simp only [mat2Cyclic2, sumBool, mat2Entry_smul, hs3]; ring
  · intro a b c
    simp only [mat2Cyclic2, sumBool]
    have H := fun i j k => hcyc (mat2Entry a i j) (mat2Entry b j k) (mat2Entry c k i)
    have := H false false false
    have := H false false true
    have := H false true false
    have := H false true true
    have := H true false false
    have := H true false true
    have := H true true false
    have := H true true true
    linarith
  · intro a b c d
    simp only [hochschildB2, mat2Cyclic2, sumBool, mat2Entry_mul, ha1, ha2, ha3]
    have H := fun i l j k => hb (mat2Entry a i l) (mat2Entry b l j) (mat2Entry c j k)
      (mat2Entry d k i)
    simp only [hochschildB2] at H
    have := H false false false false
    have := H false false false true
    have := H false false true false
    have := H false false true true
    have := H false true false false
    have := H false true false true
    have := H false true true false
    have := H false true true true
    have := H true false false false
    have := H true false false true
    have := H true false true false
    have := H true false true true
    have := H true true false false
    have := H true true false true
    have := H true true true false
    have := H true true true true
    linarith

theorem mat2_norm {α : Type} (ops : QAlgOps α) (h : IsQAlg ops) (τ : α → α → α → ℚ)
    (hτ : IsCyclic2Cocycle ops τ) (hn : IsNormalized2Cocycle ops τ) :
    IsNormalized2Cocycle (mat2Ops ops) (mat2Cyclic2 τ) := by
  have z1 : ∀ b c, τ ops.zero b c = 0 := fun b c =>
    (addmap_aux ops h (fun a => τ a b c) (fun x y => hτ.1 x y b c)).1
  unfold IsNormalized2Cocycle at hn ⊢
  intro a b
  simp only [mat2Cyclic2, sumBool, mat2Entry_one]
  simp [z1, hn]

/-! ### Part 4 infrastructure: trimmed lists of rationals as polynomials -/

theorem trimRat_getD (l : List ℚ) (n : ℕ) : ((trimRat l)[n]?).getD 0 = (l[n]?).getD 0 := by
  induction l generalizing n with
  | nil => rfl
  | cons a rest ih =>
    simp only [trimRat]
    by_cases hc : ((trimRat rest).isEmpty && a == 0) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
      cases n with
      | zero => simp [hc.2]
      | succ m =>
        have := ih m
        rw [hc.1] at this
        simpa using this
    · rw [if_neg hc]
      cases n with
      | zero => simp
      | succ m => simpa using ih m

theorem trimRat_tail (a : ℚ) (rest : List ℚ) (h : trimRat (a :: rest) = a :: rest) :
    trimRat rest = rest := by
  simp only [trimRat] at h
  split_ifs at h with hc
  exact (List.cons.inj h).2

theorem trimRat_zero (l : List ℚ) (h : trimRat l = l) (hz : ∀ n : ℕ, (l[n]?).getD 0 = 0) :
    l = [] := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    exfalso
    have ht := trimRat_tail a rest h
    have hr : rest = [] := ih ht (fun (n : ℕ) => by simpa using hz (n + 1))
    have ha : a = 0 := by simpa using hz 0
    subst hr ha
    simp [trimRat] at h

theorem trimRat_canon (l m : List ℚ) (hl : trimRat l = l) (hm : trimRat m = m)
    (h : ∀ n : ℕ, (l[n]?).getD 0 = (m[n]?).getD 0) : l = m := by
  induction l generalizing m with
  | nil =>
    exact (trimRat_zero m hm (fun n => by rw [← h n]; rfl)).symm
  | cons a rest ih =>
    cases m with
    | nil => exact trimRat_zero _ hl (fun n => by rw [h n]; rfl)
    | cons b mrest =>
      have hab : a = b := by simpa using h 0
      rw [hab, ih mrest (trimRat_tail a rest hl) (trimRat_tail b mrest hm)
        (fun (n : ℕ) => by simpa using h (n + 1))]

theorem qpoly_ext (p q : QPoly) (h : ∀ n, polyCoeff p n = polyCoeff q n) : p = q := by
  have hc := trimRat_canon p.coeffs q.coeffs p.trimmed q.trimmed h
  cases p; cases q
  simp only at hc
  subst hc
  rfl

theorem polyCoeff_ofFn (d : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    polyCoeff (polyOfFn d f) n = if n ≤ d then f n else 0 := by
  unfold polyCoeff polyOfFn
  simp only
  rw [trimRat_getD]
  by_cases h : n ≤ d
  · rw [List.getElem?_map, List.getElem?_range (by omega)]; simp [h]
  · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega)]; simp [h]

theorem polyCoeff_big (p : QPoly) (n : ℕ) (h : p.coeffs.length ≤ n) : polyCoeff p n = 0 := by
  unfold polyCoeff
  rw [List.getElem?_eq_none h]
  rfl

theorem sumRat_eq (n : ℕ) (f : ℕ → ℚ) : sumRat n f = ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => simp [sumRat]
  | succ n ih => rw [sumRat, ih, Finset.sum_range_succ _ (n + 1)]

open Polynomial in
/-- polynomial attached to a `QPoly` -/
noncomputable def toP (p : QPoly) : ℚ[X] :=
  ∑ i ∈ Finset.range p.coeffs.length, Polynomial.C (polyCoeff p i) * Polynomial.X ^ i

open Polynomial in
theorem toP_coeff (p : QPoly) (n : ℕ) : (toP p).coeff n = polyCoeff p n := by
  unfold toP
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [polyCoeff_big p n hn]

theorem toP_inj (p q : QPoly) (h : toP p = toP q) : p = q :=
  qpoly_ext p q (fun n => by rw [← toP_coeff, ← toP_coeff, h])

open Polynomial in
theorem toP_add (p q : QPoly) : toP (polyAdd p q) = toP p + toP q := by
  ext n
  rw [Polynomial.coeff_add, toP_coeff, toP_coeff, toP_coeff, polyAdd, polyCoeff_ofFn]
  split_ifs with h
  · rfl
  · rw [polyCoeff_big p n (by omega), polyCoeff_big q n (by omega)]
    simp

open Polynomial in
theorem toP_neg (p : QPoly) : toP (polyNeg p) = - toP p := by
  ext n
  rw [Polynomial.coeff_neg, toP_coeff, toP_coeff, polyNeg, polyCoeff_ofFn]
  split_ifs with h
  · rfl
  · rw [polyCoeff_big p n (by omega)]
    simp

open Polynomial in
theorem toP_smul (r : ℚ) (p : QPoly) : toP (polySmul r p) = C r * toP p := by
  ext n
  rw [Polynomial.coeff_C_mul, toP_coeff, toP_coeff, polySmul, polyCoeff_ofFn]
  split_ifs with h
  · rfl
  · rw [polyCoeff_big p n (by omega)]
    simp

open Polynomial in
theorem toP_mul (p q : QPoly) : toP (polyMul p q) = toP p * toP q := by
  ext n
  rw [Polynomial.coeff_mul, toP_coeff, polyMul, polyCoeff_ofFn, sumRat_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [toP_coeff]
  split_ifs with h
  · rfl
  · symm
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases hi' : p.coeffs.length ≤ i
    · rw [polyCoeff_big p i hi']; simp
    · rw [polyCoeff_big q (n - i) (by omega)]; simp

open Polynomial in
theorem toP_deriv (p : QPoly) : toP (polyDeriv p) = derivative (toP p) := by
  ext n
  rw [Polynomial.coeff_derivative, toP_coeff, toP_coeff, polyDeriv, polyCoeff_ofFn]
  split_ifs with h
  · push_cast; ring
  · rw [polyCoeff_big p (n + 1) (by omega)]
    simp

theorem toP_zero : toP polyZero = 0 := by
  ext n
  rw [toP_coeff]
  rfl

open Polynomial in
theorem toP_one : toP polyOne = 1 := by
  ext n
  rw [toP_coeff, polyOne, polyCoeff_ofFn, Polynomial.coeff_one]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- the Casimir polynomial `u - u ^ 2` -/
noncomputable def casP : Polynomial ℚ := Polynomial.X - Polynomial.X ^ 2

open Polynomial in
theorem toP_U : toP polyU = X := by
  ext n
  rw [toP_coeff, polyU, polyCoeff_ofFn, Polynomial.coeff_X]
  rcases n with _ | _ | n <;> simp

open Polynomial in
theorem toP_cas : toP polyCas = casP := by
  ext n
  rw [toP_coeff, polyCas, polyCoeff_ofFn, casP, Polynomial.coeff_sub, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]
  rcases n with _ | _ | _ | n <;> simp

open Polynomial in
theorem toP_two : toP polyTwoUMinus1 = C 2 * X - 1 := by
  ext n
  rw [toP_coeff, polyTwoUMinus1, polyCoeff_ofFn, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_one]
  rcases n with _ | _ | n <;> simp

theorem toP_pow (p : QPoly) (n : ℕ) : toP (polyPow p n) = (toP p) ^ n := by
  induction n with
  | zero => rw [polyPow, toP_one, pow_zero]
  | succ n ih => rw [polyPow, toP_mul, ih, pow_succ, mul_comm]

/-- integral over `[0,1]` as a linear functional -/
noncomputable def intJ (P : Polynomial ℚ) : ℚ := P.sum (fun n a => a / ((n : ℚ) + 1))

theorem intJ_add (P Q : Polynomial ℚ) : intJ (P + Q) = intJ P + intJ Q := by
  unfold intJ
  apply Polynomial.sum_add_index
  · intro i; simp
  · intro i a b; ring

open Polynomial in
theorem intJ_smul (r : ℚ) (P : Polynomial ℚ) : intJ (C r * P) = r * intJ P := by
  unfold intJ
  rw [← Polynomial.smul_eq_C_mul, Polynomial.sum_smul_index]
  · rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro i; simp

theorem intJ_eq (P : Polynomial ℚ) (N : ℕ) (hN : ∀ n, N < n → P.coeff n = 0) :
    intJ P = ∑ n ∈ Finset.range (N + 1), P.coeff n / ((n : ℚ) + 1) := by
  unfold intJ
  apply Polynomial.sum_over_range'
  · intro n; simp
  · have := (Polynomial.natDegree_le_iff_coeff_eq_zero).mpr hN
    omega

theorem polyInt01_eq (p : QPoly) : polyInt01 p = intJ (toP p) := by
  rw [intJ_eq (toP p) p.coeffs.length, polyInt01, sumRat_eq]
  · apply Finset.sum_congr rfl
    intro n _
    rw [toP_coeff]
    push_cast
    rfl
  · intro n hn
    rw [toP_coeff, polyCoeff_big p n (by omega)]

open Polynomial in
theorem intJ_deriv (P : Polynomial ℚ) : intJ (derivative P) = P.eval 1 - P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, intJ_add, hp, hq, eval_add, eval_add]; ring
  | monomial n a =>
    rcases n with _ | n
    · simp [intJ]
    · rw [derivative_monomial]
      unfold intJ
      rw [Nat.add_sub_cancel, Polynomial.sum_monomial_index (a * ((n + 1 : ℕ) : ℚ)) _ (by simp)]
      simp only [eval_monomial, one_pow, mul_one, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero,
        add_tsub_cancel_right]
      have : ((n : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp

/-! ### Sphere elements as finitely supported coefficient functions -/

theorem qpoly_empty (a : QPoly) (h : a.coeffs.isEmpty = true) : a = polyZero := by
  apply qpoly_ext
  intro n
  simp only [List.isEmpty_iff] at h
  simp [polyCoeff, h, polyZero]

theorem trimPolyList_getD (l : List QPoly) (n : ℕ) :
    ((trimPolyList l)[n]?).getD polyZero = (l[n]?).getD polyZero := by
  induction l generalizing n with
  | nil => rfl
  | cons a rest ih =>
    simp only [trimPolyList]
    by_cases hc : ((trimPolyList rest).isEmpty && a.coeffs.isEmpty) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true] at hc
      have ha := qpoly_empty a hc.2
      have hr : trimPolyList rest = [] := by simpa using hc.1
      cases n with
      | zero => simp [ha]
      | succ m =>
        have := ih m
        rw [hr] at this
        simpa using this
    · rw [if_neg hc]
      cases n with
      | zero => simp
      | succ m => simpa using ih m

theorem trimPolyList_tail (a : QPoly) (rest : List QPoly)
    (h : trimPolyList (a :: rest) = a :: rest) : trimPolyList rest = rest := by
  simp only [trimPolyList] at h
  split_ifs at h with hc
  exact (List.cons.inj h).2

theorem trimPolyList_zero (l : List QPoly) (h : trimPolyList l = l)
    (hz : ∀ n : ℕ, (l[n]?).getD polyZero = polyZero) : l = [] := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    exfalso
    have ht := trimPolyList_tail a rest h
    have hr : rest = [] := ih ht (fun (n : ℕ) => by simpa using hz (n + 1))
    have ha : a = polyZero := by simpa using hz 0
    subst hr ha
    simp [trimPolyList, polyZero] at h

theorem trimPolyList_canon (l m : List QPoly) (hl : trimPolyList l = l)
    (hm : trimPolyList m = m)
    (h : ∀ n : ℕ, (l[n]?).getD polyZero = (m[n]?).getD polyZero) : l = m := by
  induction l generalizing m with
  | nil =>
    exact (trimPolyList_zero m hm (fun n => by rw [← h n]; rfl)).symm
  | cons a rest ih =>
    cases m with
    | nil => exact trimPolyList_zero _ hl (fun n => by rw [h n]; rfl)
    | cons b mrest =>
      have hab : a = b := by simpa using h 0
      rw [hab, ih mrest (trimPolyList_tail a rest hl) (trimPolyList_tail b mrest hm)
        (fun (n : ℕ) => by simpa using h (n + 1))]

theorem sphere_ext (f g : SphereElem) (h : ∀ k, sphereCoeff f k = sphereCoeff g k) : f = g := by
  have h0 : f.zero = g.zero := h 0
  have hp : f.pos = g.pos := trimPolyList_canon _ _ f.pos_trimmed g.pos_trimmed
    (fun n => h (Int.ofNat (n + 1)))
  have hn : f.neg = g.neg := trimPolyList_canon _ _ f.neg_trimmed g.neg_trimmed
    (fun n => h (Int.negSucc n))
  cases f; cases g
  simp only at h0 hp hn
  subst h0 hp hn
  rfl

theorem sphereCoeff_ofFn (B : ℕ) (h : ℤ → QPoly) (k : ℤ) :
    sphereCoeff (sphereOfFn B h) k = if k.natAbs ≤ B then h k else polyZero := by
  rcases k with (_ | i) | i
  · simp [sphereCoeff, sphereOfFn]
  · show ((trimPolyList ((List.range B).map (fun i => h (Int.ofNat (i + 1)))))[i]?).getD
      polyZero = _
    rw [trimPolyList_getD]
    by_cases hi : i < B
    · rw [List.getElem?_map, List.getElem?_range hi, if_pos (by simp; omega)]; rfl
    · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega), if_neg (by simp; omega)]
      rfl
  · show ((trimPolyList ((List.range B).map (fun i => h (Int.negSucc i))))[i]?).getD
      polyZero = _
    rw [trimPolyList_getD]
    by_cases hi : i < B
    · rw [List.getElem?_map, List.getElem?_range hi, if_pos (by simp; omega)]; rfl
    · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega), if_neg (by simp; omega)]
      rfl

theorem sphereCoeff_big (f : SphereElem) (k : ℤ) (hk : sphereBound f < k.natAbs) :
    sphereCoeff f k = polyZero := by
  unfold sphereBound at hk
  rcases k with (_ | i) | i
  · simp at hk
  · show (f.pos[i]?).getD polyZero = polyZero
    rw [List.getElem?_eq_none (by simp at hk; omega)]; rfl
  · show (f.neg[i]?).getD polyZero = polyZero
    rw [List.getElem?_eq_none (by simp at hk; omega)]; rfl

theorem toP_ofFn (B : ℕ) (h : ℤ → QPoly) (k : ℤ) (hz : B < k.natAbs → toP (h k) = 0) :
    toP (sphereCoeff (sphereOfFn B h) k) = toP (h k) := by
  rw [sphereCoeff_ofFn]
  split_ifs with hk
  · rfl
  · rw [toP_zero, hz (by omega)]

theorem toP_coeff_big (f : SphereElem) (k : ℤ) (hk : sphereBound f < k.natAbs) :
    toP (sphereCoeff f k) = 0 := by
  rw [sphereCoeff_big f k hk, toP_zero]

/-- the Laurent model -/
abbrev LM := AddMonoidAlgebra (Polynomial ℚ) ℤ

/-- coefficient function of the model -/
noncomputable def phiFun (f : SphereElem) (k : ℤ) : Polynomial ℚ :=
  toP (sphereCoeff f k) * casP ^ k.toNat

theorem phiFun_supp (f : SphereElem) (k : ℤ) (hk : phiFun f k ≠ 0) :
    k ∈ Finset.Icc (-(sphereBound f : ℤ)) (sphereBound f) := by
  by_contra hc
  apply hk
  rw [phiFun, toP_coeff_big f k]
  · simp
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hc
    omega

/-- the embedding of the sphere algebra into the Laurent model -/
noncomputable def Phi (f : SphereElem) : LM :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset _ (phiFun f) (phiFun_supp f))

theorem Phi_coeff (f : SphereElem) (k : ℤ) : (Phi f).coeff k = phiFun f k := by
  simp [Phi, Finsupp.onFinset_apply]

theorem LM_ext (F G : LM) (h : ∀ k, F.coeff k = G.coeff k) : F = G :=
  AddMonoidAlgebra.coeff_inj.mp (Finsupp.ext h)

theorem casP_ne : casP ≠ 0 := by
  intro h
  have := congrArg (fun P => Polynomial.coeff P 1) h
  simp [casP, Polynomial.coeff_X, Polynomial.coeff_X_pow] at this

theorem Phi_inj (f g : SphereElem) (h : Phi f = Phi g) : f = g := by
  apply sphere_ext
  intro k
  apply toP_inj
  have := congrArg (fun F : LM => F.coeff k) h
  simp only [Phi_coeff, phiFun] at this
  exact mul_right_cancel₀ (pow_ne_zero _ casP_ne) this

theorem Phi_coeff_big (f : SphereElem) (k : ℤ) (hk : sphereBound f < k.natAbs) :
    (Phi f).coeff k = 0 := by
  rw [Phi_coeff, phiFun, toP_coeff_big f k hk, zero_mul]

theorem Phi_add (f g : SphereElem) : Phi (sphereAdd f g) = Phi f + Phi g := by
  apply LM_ext; intro k
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Phi_coeff, Phi_coeff, Phi_coeff, phiFun,
    phiFun, phiFun, sphereAdd, toP_ofFn, toP_add, add_mul]
  intro hk
  rw [toP_add, toP_coeff_big f k (by unfold sphereBound at *; omega),
    toP_coeff_big g k (by unfold sphereBound at *; omega), add_zero]

theorem Phi_neg (f : SphereElem) : Phi (sphereNeg f) = - Phi f := by
  apply LM_ext; intro k
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, Phi_coeff, Phi_coeff, phiFun,
    phiFun, sphereNeg, toP_ofFn, toP_neg, neg_mul]
  intro hk
  rw [toP_neg, toP_coeff_big f k hk, neg_zero]

theorem Phi_smul (r : ℚ) (f : SphereElem) :
    Phi (sphereSmul r f) = (Polynomial.C r) • Phi f := by
  apply LM_ext; intro k
  rw [AddMonoidAlgebra.coeff_smul_apply, Phi_coeff, Phi_coeff, phiFun,
    phiFun, sphereSmul, toP_ofFn, toP_smul, smul_eq_mul, mul_assoc]
  intro hk
  rw [toP_smul, toP_coeff_big f k hk, mul_zero]

theorem Phi_zero : Phi sphereZero = 0 := by
  apply LM_ext; intro k
  rw [Phi_coeff, phiFun]
  rcases k with (_ | i) | i <;> simp [sphereCoeff, sphereZero, toP_zero]

theorem Phi_one : Phi sphereOne = 1 := by
  apply LM_ext; intro k
  rw [Phi_coeff, phiFun, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rcases k with (_ | i) | i <;> simp [sphereCoeff, sphereOne, toP_zero, toP_one] <;> omega

theorem sumIcc_range {M : Type} [AddCommMonoid M] (B : ℕ) (G : ℤ → M) :
    ∑ k ∈ Finset.Icc (-(B : ℤ)) B, G k = ∑ j ∈ Finset.range (2 * B + 1), G ((j : ℤ) - B) := by
  symm
  apply Finset.sum_nbij' (fun (j : ℕ) => (j : ℤ) - B) (fun (k : ℤ) => (k + B).toNat)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hk ⊢
    omega
  · intro j _
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    omega
  · intro j _
    rfl

theorem toP_sumPolyRange (B : ℕ) (F : ℤ → QPoly) :
    toP (sumPolyRange B F) = ∑ k ∈ Finset.Icc (-(B : ℤ)) B, toP (F k) := by
  rw [sumIcc_range]
  have key : ∀ n, toP (sumPolyRange.go B F n) =
      ∑ j ∈ Finset.range (n + 1), toP (F ((j : ℤ) - B)) := by
    intro n
    induction n with
    | zero => simp [sumPolyRange.go]
    | succ n ih =>
      rw [sumPolyRange.go, toP_add, ih, Finset.sum_range_succ _ (n + 1)]
      push_cast
      rfl
  exact key (2 * B)

theorem LM_mul_coeff (F G : LM) (B : ℕ) (hF : ∀ k : ℤ, B < k.natAbs → F.coeff k = 0) (r : ℤ) :
    (F * G).coeff r = ∑ k ∈ Finset.Icc (-(B : ℤ)) B, F.coeff k * G.coeff (r - k) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  rw [Finsupp.sum_of_support_subset F.coeff (s := Finset.Icc (-(B : ℤ)) B)]
  · apply Finset.sum_congr rfl
    intro k _
    congr 2
    ring
  · intro k hk
    rw [Finsupp.mem_support_iff] at hk
    simp only [Finset.mem_Icc]
    by_contra hc
    exact hk (hF k (by omega))
  · intro i _
    simp

theorem casExp_toNat (k l : ℤ) : casExp k l + (k + l).toNat = k.toNat + l.toNat := by
  unfold casExp; omega

theorem Phi_mul (f g : SphereElem) : Phi (sphereMul f g) = Phi f * Phi g := by
  apply LM_ext; intro r
  rw [LM_mul_coeff (Phi f) (Phi g) (sphereBound f) (Phi_coeff_big f), Phi_coeff, phiFun,
    sphereMul]
  rw [toP_ofFn, toP_sumPolyRange, Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Phi_coeff, Phi_coeff, phiFun, phiFun, toP_mul, toP_mul, toP_pow, toP_cas]
    have e := casExp_toNat k (r - k)
    rw [show k + (r - k) = r by ring] at e
    calc toP (sphereCoeff f k) * toP (sphereCoeff g (r - k)) * casP ^ casExp k (r - k) *
          casP ^ r.toNat
        = toP (sphereCoeff f k) * toP (sphereCoeff g (r - k)) *
          casP ^ (casExp k (r - k) + r.toNat) := by rw [pow_add]; ring
      _ = toP (sphereCoeff f k) * toP (sphereCoeff g (r - k)) *
          casP ^ (k.toNat + (r - k).toNat) := by rw [e]
      _ = _ := by rw [pow_add]; ring
  · intro hr
    rw [toP_sumPolyRange]
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [toP_mul, toP_mul, toP_coeff_big g (r - k) (by unfold sphereBound at *; omega)]
    simp

/-! ### Derivations on the Laurent model and the bracket -/

open Polynomial in
/-- coefficientwise `d/du` -/
noncomputable def dU (F : LM) : LM :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (⇑(derivative : ℚ[X] →ₗ[ℚ] ℚ[X]))
    (map_zero _) F.coeff)

theorem dT_supp (F : LM) (k : ℤ) (hk : Polynomial.C (k : ℚ) * F.coeff k ≠ 0) :
    k ∈ F.coeff.support := by
  rw [Finsupp.mem_support_iff]
  intro h
  apply hk
  rw [h, mul_zero]

/-- the degree derivation `T d/dT` -/
noncomputable def dT (F : LM) : LM :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset F.coeff.support
    (fun k => Polynomial.C (k : ℚ) * F.coeff k) (dT_supp F))

theorem dU_coeff (F : LM) (k : ℤ) : (dU F).coeff k = Polynomial.derivative (F.coeff k) := by
  simp [dU]

theorem dT_coeff (F : LM) (k : ℤ) : (dT F).coeff k = Polynomial.C (k : ℚ) * F.coeff k := by
  simp [dT, Finsupp.onFinset_apply]

theorem dU_add (F G : LM) : dU (F + G) = dU F + dU G := by
  apply LM_ext; intro k
  simp only [dU_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.derivative_add]

theorem dT_add (F G : LM) : dT (F + G) = dT F + dT G := by
  apply LM_ext; intro k
  simp only [dT_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]

theorem dU_zero : dU 0 = 0 := by
  apply LM_ext; intro k
  simp [dU_coeff]

theorem dT_zero : dT 0 = 0 := by
  apply LM_ext; intro k
  simp [dT_coeff]

theorem dU_single (a : ℤ) (p : Polynomial ℚ) :
    dU (AddMonoidAlgebra.single a p) = AddMonoidAlgebra.single a (Polynomial.derivative p) := by
  apply LM_ext; intro k
  rw [dU_coeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

theorem dT_single (a : ℤ) (p : Polynomial ℚ) :
    dT (AddMonoidAlgebra.single a p) =
      AddMonoidAlgebra.single a (Polynomial.C (a : ℚ) * p) := by
  apply LM_ext; intro k
  rw [dT_coeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · simp

theorem dU_mul (F G : LM) : dU (F * G) = dU F * G + F * dU G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dU_zero]
  | add F₁ F₂ h₁ h₂ => rw [add_mul, dU_add, h₁, h₂, dU_add]; ring
  | single a p =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [dU_zero]
    | add G₁ G₂ h₁ h₂ => rw [mul_add, dU_add, h₁, h₂, dU_add]; ring
    | single b q =>
      rw [AddMonoidAlgebra.single_mul_single, dU_single, dU_single, dU_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        ← AddMonoidAlgebra.single_add, Polynomial.derivative_mul]

theorem dT_mul (F G : LM) : dT (F * G) = dT F * G + F * dT G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dT_zero]
  | add F₁ F₂ h₁ h₂ => rw [add_mul, dT_add, h₁, h₂, dT_add]; ring
  | single a p =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [dT_zero]
    | add G₁ G₂ h₁ h₂ => rw [mul_add, dT_add, h₁, h₂, dT_add]; ring
    | single b q =>
      rw [AddMonoidAlgebra.single_mul_single, dT_single, dT_single, dT_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        ← AddMonoidAlgebra.single_add]
      congr 1
      push_cast
      rw [Polynomial.C_add]
      ring

theorem dU_smul (r : ℚ) (F : LM) : dU (Polynomial.C r • F) = Polynomial.C r • dU F := by
  apply LM_ext; intro k
  simp only [dU_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    Polynomial.derivative_C_mul]

theorem dT_smul (r : ℚ) (F : LM) : dT (Polynomial.C r • F) = Polynomial.C r • dT F := by
  apply LM_ext; intro k
  simp only [dT_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  ring

/-- the Poisson bracket on the Laurent model -/
noncomputable def Br (F G : LM) : LM := dU F * dT G - dT F * dU G

theorem Br_leib2 (F G H : LM) : Br F (G * H) = Br F G * H + G * Br F H := by
  unfold Br; rw [dU_mul, dT_mul]; ring

theorem Br_leib1 (F G H : LM) : Br (F * G) H = F * Br G H + Br F H * G := by
  unfold Br; rw [dU_mul, dT_mul]; ring

theorem Br_anti (F G : LM) : Br F G = - Br G F := by
  unfold Br; ring

theorem Br_add1 (F₁ F₂ G : LM) : Br (F₁ + F₂) G = Br F₁ G + Br F₂ G := by
  unfold Br; rw [dU_add, dT_add]; ring

theorem Br_add2 (F G₁ G₂ : LM) : Br F (G₁ + G₂) = Br F G₁ + Br F G₂ := by
  unfold Br; rw [dU_add, dT_add]; ring

theorem Br_smul1 (r : ℚ) (F G : LM) : Br (Polynomial.C r • F) G = Polynomial.C r • Br F G := by
  unfold Br; rw [dU_smul, dT_smul]
  simp only [Algebra.smul_def]; ring

theorem Br_smul2 (r : ℚ) (F G : LM) : Br F (Polynomial.C r • G) = Polynomial.C r • Br F G := by
  unfold Br; rw [dU_smul, dT_smul]
  simp only [Algebra.smul_def]; ring

/-! ### The term identity behind the bracket formula -/

open Polynomial in
theorem dcas : derivative casP = 1 - C 2 * X := by
  rw [casP, derivative_sub, derivative_X, derivative_X_pow]
  norm_num

open Polynomial in
theorem dpc_succ (P : ℚ[X]) (N : ℕ) :
    derivative (P * casP ^ (N + 1)) =
      derivative P * casP ^ (N + 1) + P * (C ((N : ℚ) + 1) * casP ^ N * (1 - C 2 * X)) := by
  rw [derivative_mul, derivative_pow, dcas]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]

open Polynomial in
theorem dpc (P : ℚ[X]) (n : ℕ) :
    derivative (P * casP ^ n) =
      derivative P * casP ^ n + P * (C (n : ℚ) * casP ^ (n - 1) * (1 - C 2 * X)) := by
  rcases n with _ | N
  · simp
  · rw [dpc_succ]
    simp

open Polynomial in
theorem term_id (P Q : ℚ[X]) (k l : ℤ) :
    ((C (l : ℚ) * (derivative P * Q) + -(C (k : ℚ) * (P * derivative Q))) * casP ^ (casExp k l) +
      (if casExp k l = 0 then 0 else
        C (poissonSign k l) * (P * Q * (casP ^ (casExp k l - 1) * (C 2 * X - 1))))) *
      casP ^ ((k + l).toNat) =
    derivative (P * casP ^ k.toNat) * (C (l : ℚ) * (Q * casP ^ l.toNat)) -
      (C (k : ℚ) * (P * casP ^ k.toNat)) * derivative (Q * casP ^ l.toNat) := by
  have hcas := casExp_toNat k l
  rcases le_or_gt 0 k with hk | hk <;> rcases le_or_gt 0 l with hl | hl
  · -- both nonnegative
    have hm : casExp k l = 0 := by unfold casExp; omega
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    rw [hm, if_pos rfl, show ((a : ℤ) + (b : ℤ)).toNat = a + b by omega]
    simp only [Int.toNat_natCast, Int.cast_natCast, pow_zero, mul_one, add_zero]
    rw [dpc, dpc]
    rcases a with _ | a <;> rcases b with _ | b <;>
      simp only [Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero, zero_add,
        Nat.add_sub_cancel, pow_zero, Nat.cast_add, Nat.cast_one, Nat.zero_sub, Int.cast_zero,
        Int.cast_add, Int.cast_one, Int.cast_natCast, neg_zero, sub_zero, mul_one] <;>
      ring
  · -- k ≥ 0, l < 0
    rcases eq_or_lt_of_le hk with hk0 | hk0
    · subst hk0
      have hm : casExp 0 l = 0 := by unfold casExp; omega
      rw [hm, if_pos rfl, show ((0 : ℤ) + l).toNat = 0 by omega,
        show l.toNat = 0 by omega]
      simp
      ring
    · obtain ⟨M, hM⟩ : ∃ M, casExp k l = M + 1 := ⟨casExp k l - 1, by unfold casExp; omega⟩
      set t := (k + l).toNat with ht
      have hkN : k.toNat = M + 1 + t := by omega
      have hlN : l.toNat = 0 := by omega
      have hkQ : (k : ℚ) = ((M + 1 + t : ℕ) : ℚ) := by
        have : k = ((M + 1 + t : ℕ) : ℤ) := by omega
        rw [this]; push_cast; ring
      have hps : poissonSign k l = -((k : ℚ) * (l : ℚ)) := by
        unfold poissonSign
        rw [if_pos (by simp [hk0, hl])]
        push_cast; ring
      rw [hM, if_neg (by omega), hps, hkN, hlN, Nat.add_sub_cancel,
        show M + 1 + t = (M + t) + 1 by ring, dpc_succ, hkQ]
      simp only [pow_zero, mul_one, Polynomial.derivative_mul, Polynomial.derivative_one,
        mul_zero, add_zero, map_neg, map_mul]
      push_cast
      simp only [map_add, map_natCast, map_one]
      rw [pow_add, pow_add, pow_succ]
      ring
  · -- k < 0, l ≥ 0
    rcases eq_or_lt_of_le hl with hl0 | hl0
    · subst hl0
      have hm : casExp k 0 = 0 := by unfold casExp; omega
      rw [hm, if_pos rfl, show (k + 0).toNat = 0 by omega,
        show k.toNat = 0 by omega]
      simp
      ring
    · obtain ⟨M, hM⟩ : ∃ M, casExp k l = M + 1 := ⟨casExp k l - 1, by unfold casExp; omega⟩
      set t := (k + l).toNat with ht
      have hlN : l.toNat = M + 1 + t := by omega
      have hkN : k.toNat = 0 := by omega
      have hlQ : (l : ℚ) = ((M + 1 + t : ℕ) : ℚ) := by
        have : l = ((M + 1 + t : ℕ) : ℤ) := by omega
        rw [this]; push_cast; ring
      have hps : poissonSign k l = (k : ℚ) * (l : ℚ) := by
        unfold poissonSign
        rw [if_neg (by simp; omega), if_pos (by simp [hk, hl0])]
        push_cast; ring
      rw [hM, if_neg (by omega), hps, hkN, hlN, Nat.add_sub_cancel,
        show M + 1 + t = (M + t) + 1 by ring, dpc_succ, hlQ]
      simp only [pow_zero, mul_one, Polynomial.derivative_mul, Polynomial.derivative_one,
        mul_zero, add_zero, map_neg, map_mul]
      push_cast
      simp only [map_add, map_natCast, map_one]
      rw [pow_add, pow_add, pow_succ]
      ring
  · -- both negative
    have hm : casExp k l = 0 := by unfold casExp; omega
    rw [hm, if_pos rfl, show (k + l).toNat = 0 by omega, show k.toNat = 0 by omega,
      show l.toNat = 0 by omega]
    simp
    ring

/-! ### Bracket correspondence and the integral -/

open Polynomial in
theorem toP_term (p q : QPoly) (k l : ℤ) :
    toP (spherePoissonTerm p q k l) * casP ^ ((k + l).toNat) =
      derivative (toP p * casP ^ k.toNat) * (C (l : ℚ) * (toP q * casP ^ l.toNat)) -
      (C (k : ℚ) * (toP p * casP ^ k.toNat)) * derivative (toP q * casP ^ l.toNat) := by
  rw [← term_id]
  unfold spherePoissonTerm
  simp only [toP_add, toP_mul, toP_smul, toP_neg, toP_deriv, toP_pow, toP_cas, toP_two]
  congr 2
  split_ifs
  · exact toP_zero
  · rw [toP_smul, toP_mul, toP_mul, toP_mul, toP_pow, toP_cas, toP_two]

theorem toP_term_zero (p : QPoly) (k l : ℤ) : toP (spherePoissonTerm p polyZero k l) = 0 := by
  have := toP_term p polyZero k l
  rw [toP_zero] at this
  simp only [zero_mul, mul_zero, Polynomial.derivative_zero, sub_zero] at this
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff'.mp h).1 casP_ne

theorem dU_Phi_big (f : SphereElem) (k : ℤ) (hk : sphereBound f < k.natAbs) :
    (dU (Phi f)).coeff k = 0 := by
  rw [dU_coeff, Phi_coeff_big f k hk, Polynomial.derivative_zero]

theorem dT_Phi_big (f : SphereElem) (k : ℤ) (hk : sphereBound f < k.natAbs) :
    (dT (Phi f)).coeff k = 0 := by
  rw [dT_coeff, Phi_coeff_big f k hk, mul_zero]

theorem Phi_poisson (g h : SphereElem) : Phi (spherePoisson g h) = Br (Phi g) (Phi h) := by
  apply LM_ext; intro r
  unfold Br
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    LM_mul_coeff _ _ (sphereBound g) (dU_Phi_big g),
    LM_mul_coeff _ _ (sphereBound g) (dT_Phi_big g), ← Finset.sum_sub_distrib,
    Phi_coeff, phiFun, spherePoisson]
  rw [toP_ofFn, toP_sumPolyRange, Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro k _
    rw [dU_coeff, dT_coeff, dT_coeff, dU_coeff, Phi_coeff, Phi_coeff, phiFun, phiFun]
    have := toP_term (sphereCoeff g k) (sphereCoeff h (r - k)) k (r - k)
    rw [show k + (r - k) = r by ring] at this
    rw [this]
  · intro hr
    rw [toP_sumPolyRange]
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [sphereCoeff_big h (r - k) (by unfold sphereBound at *; omega), toP_term_zero]

theorem intJ_zero : intJ 0 = 0 := by simp [intJ]

theorem intJ_sum {ι : Type} (s : Finset ι) (F : ι → Polynomial ℚ) :
    intJ (∑ i ∈ s, F i) = ∑ i ∈ s, intJ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intJ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, intJ_add, ih]

theorem intJ_neg (P : Polynomial ℚ) : intJ (-P) = - intJ P := by
  have := intJ_add P (-P)
  rw [add_neg_cancel, intJ_zero] at this
  linarith

theorem intJ_sub (P Q : Polynomial ℚ) : intJ (P - Q) = intJ P - intJ Q := by
  rw [sub_eq_add_neg, intJ_add, intJ_neg]; ring

open Polynomial in
theorem intJ_bracket (g h : SphereElem) : intJ ((Br (Phi g) (Phi h)).coeff 0) = 0 := by
  unfold Br
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    LM_mul_coeff _ _ (sphereBound g) (dU_Phi_big g),
    LM_mul_coeff _ _ (sphereBound g) (dT_Phi_big g), ← Finset.sum_sub_distrib, intJ_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [dU_coeff, dT_coeff, dT_coeff, dU_coeff, Phi_coeff, Phi_coeff, phiFun, phiFun]
  have e : ∀ G H : ℚ[X],
      derivative G * (C (((0 - k : ℤ)) : ℚ) * H) - C (k : ℚ) * G * derivative H =
      C (-(k : ℚ)) * derivative (G * H) := by
    intro G H
    have hc : C (((0 - k : ℤ)) : ℚ) = -C (k : ℚ) := by
      rw [← Polynomial.C_neg]; congr 1; push_cast; ring
    rw [hc, derivative_mul, Polynomial.C_neg]; ring
  rw [e, intJ_smul, intJ_deriv]
  set G := toP (sphereCoeff g k) * casP ^ k.toNat
  set H := toP (sphereCoeff h (0 - k)) * casP ^ (0 - k).toNat
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  · have hev : ∀ x : ℚ, x = 0 ∨ x = 1 → (G * H).eval x = 0 := by
      intro x hx
      have hc : casP.eval x = 0 := by
        rcases hx with rfl | rfl <;> simp [casP]
      have hpos : 0 < k.toNat + (0 - k).toNat := by omega
      simp only [G, H, eval_mul, eval_pow, hc]
      have h0 : (0 : ℚ) ^ k.toNat * (0 : ℚ) ^ (0 - k).toNat = 0 := by
        rw [← pow_add]; exact zero_pow (by omega)
      linear_combination (eval x (toP (sphereCoeff g k)) * eval x (toP (sphereCoeff h (0 - k)))) * h0
    rw [hev 1 (Or.inr rfl), hev 0 (Or.inl rfl)]
    ring

/-! ### The sphere algebra, its trace and its cyclic cocycle -/

/-- evaluation of the integral on the degree-zero part -/
noncomputable def ellJ (X : LM) : ℚ := intJ (X.coeff 0)

theorem ellJ_add (X Y : LM) : ellJ (X + Y) = ellJ X + ellJ Y := by
  unfold ellJ; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, intJ_add]

theorem ellJ_sub (X Y : LM) : ellJ (X - Y) = ellJ X - ellJ Y := by
  unfold ellJ; rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, intJ_sub]

theorem ellJ_zero : ellJ 0 = 0 := by
  unfold ellJ; simp [intJ_zero]

theorem ellJ_smul (r : ℚ) (X : LM) : ellJ (Polynomial.C r • X) = r * ellJ X := by
  unfold ellJ; rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, intJ_smul]

theorem trace_eq (f : SphereElem) : sphereTrace0 f = ellJ (Phi f) := by
  unfold sphereTrace0 ellJ
  rw [Phi_coeff, phiFun, polyInt01_eq]
  simp only [Int.toNat_zero, pow_zero, mul_one]
  rfl

theorem cyc_eq (f g h : SphereElem) :
    sphereCyclic2 f g h = ellJ (Phi f * Br (Phi g) (Phi h)) := by
  unfold sphereCyclic2
  rw [trace_eq, Phi_mul, Phi_poisson]

theorem sphere_isQAlg : IsQAlg sphereOps := by
  have ea : ∀ a b, sphereOps.add a b = sphereAdd a b := fun _ _ => rfl
  have em : ∀ a b, sphereOps.mul a b = sphereMul a b := fun _ _ => rfl
  have en : ∀ a, sphereOps.neg a = sphereNeg a := fun _ => rfl
  have es : ∀ r a, sphereOps.smul r a = sphereSmul r a := fun _ _ => rfl
  have e0 : sphereOps.zero = sphereZero := rfl
  have e1 : sphereOps.one = sphereOne := rfl
  constructor <;> intros <;> apply Phi_inj <;>
    simp only [ea, em, en, es, e0, e1, Phi_add, Phi_mul, Phi_neg, Phi_smul, Phi_zero, Phi_one]
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · rw [smul_add]
  · rw [Polynomial.C_add, add_smul]
  · rw [Polynomial.C_mul, mul_smul]
  · rw [Polynomial.C_1, one_smul]
  · rw [smul_mul_assoc]
  · rw [mul_smul_comm]

theorem sphere_comm (a b : SphereElem) : sphereMul a b = sphereMul b a := by
  apply Phi_inj; rw [Phi_mul, Phi_mul, mul_comm]

theorem sphere_trace : IsHochschild0Cocycle sphereOps sphereTrace0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    show sphereTrace0 (sphereAdd a b) = _
    rw [trace_eq, trace_eq, trace_eq, Phi_add, ellJ_add]
  · intro r a
    show sphereTrace0 (sphereSmul r a) = _
    rw [trace_eq, trace_eq, Phi_smul, ellJ_smul]
  · intro a b
    show sphereTrace0 (sphereMul a b) - sphereTrace0 (sphereMul b a) = 0
    rw [sphere_comm, sub_self]

theorem sphere_cyclic : IsCyclic2Cocycle sphereOps sphereCyclic2 := by
  have ea : ∀ a b, sphereOps.add a b = sphereAdd a b := fun _ _ => rfl
  have em : ∀ a b, sphereOps.mul a b = sphereMul a b := fun _ _ => rfl
  have es : ∀ r a, sphereOps.smul r a = sphereSmul r a := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ b c
    simp only [ea, cyc_eq, Phi_add, add_mul, ellJ_add]
  · intro r a b c
    simp only [es, cyc_eq, Phi_smul, smul_mul_assoc, ellJ_smul]
  · intro a b₁ b₂ c
    simp only [ea, cyc_eq, Phi_add, Br_add1, mul_add, ellJ_add]
  · intro r a b c
    simp only [es, cyc_eq, Phi_smul, Br_smul1, mul_smul_comm, ellJ_smul]
  · intro a b c₁ c₂
    simp only [ea, cyc_eq, Phi_add, Br_add2, mul_add, ellJ_add]
  · intro r a b c
    simp only [es, cyc_eq, Phi_smul, Br_smul2, mul_smul_comm, ellJ_smul]
  · intro a b c
    rw [cyc_eq, cyc_eq]
    have key : Phi a * Br (Phi b) (Phi c) - Phi c * Br (Phi a) (Phi b) =
        Br (Phi b) (Phi (sphereMul c a)) := by
      rw [Phi_mul, Br_leib2, Br_anti (Phi b) (Phi a)]; ring
    have := congrArg ellJ key
    rw [ellJ_sub] at this
    have hz : ellJ (Br (Phi b) (Phi (sphereMul c a))) = 0 := intJ_bracket b (sphereMul c a)
    linarith
  · intro a b c d
    unfold hochschildB2
    simp only [em, cyc_eq, Phi_mul]
    have key : Phi a * Phi b * Br (Phi c) (Phi d) - Phi a * Br (Phi b * Phi c) (Phi d) +
        Phi a * Br (Phi b) (Phi c * Phi d) - Phi d * Phi a * Br (Phi b) (Phi c) = 0 := by
      rw [Br_leib1, Br_leib2]; ring
    have := congrArg ellJ key
    rw [ellJ_sub, ellJ_add, ellJ_sub, ellJ_zero] at this
    exact this

theorem sphere_norm : IsNormalized2Cocycle sphereOps sphereCyclic2 := by
  intro a b
  show sphereCyclic2 sphereOne a b = 0
  rw [cyc_eq, Phi_one, one_mul]
  exact intJ_bracket a b

/-! ### Concrete computations -/

instance qpolyDecEq : DecidableEq QPoly := fun p q =>
  decidable_of_iff (p.coeffs = q.coeffs) (by cases p; cases q; simp)

instance sphereDecEq : DecidableEq SphereElem := fun p q =>
  decidable_of_iff (p.neg = q.neg ∧ p.zero = q.zero ∧ p.pos = q.pos) (by cases p; cases q; simp)

instance mat2DecEq {α : Type} [DecidableEq α] : DecidableEq (Mat2 α) := fun p q =>
  decidable_of_iff (p.a00 = q.a00 ∧ p.a01 = q.a01 ∧ p.a10 = q.a10 ∧ p.a11 = q.a11)
    (by cases p; cases q; simp)

theorem bott_idem : IsIdempotent (mat2Ops sphereOps) bottIdem := by
  unfold IsIdempotent; decide +kernel

theorem triv_idem : IsIdempotent (mat2Ops sphereOps) trivIdem := by
  unfold IsIdempotent; decide +kernel

theorem bott_tr : mat2Trace0 sphereTrace0 bottIdem = 1 := by decide +kernel

theorem triv_tr : mat2Trace0 sphereTrace0 trivIdem = 1 := by decide +kernel

theorem bott_cyc : mat2Cyclic2 sphereCyclic2 bottIdem bottIdem bottIdem = 1 := by decide +kernel

theorem triv_cyc : mat2Cyclic2 sphereCyclic2 trivIdem trivIdem trivIdem = 0 := by decide +kernel

theorem bott_ne0 : bottIdem ≠ (mat2Ops sphereOps).zero := by decide +kernel

theorem bott_ne1 : bottIdem ≠ (mat2Ops sphereOps).one := by decide +kernel

end OMA.S_mo_430264

open OMA.S_mo_430264 in
theorem OMA.solution : type_of% @OMA.S_mo_430264.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, z2_aux⟩, ?_, ?_⟩
  · intro α ops h τ hτ e x he hx
    exact tangent_aux ops h τ hτ e x he hx
  · intro α ops h τ hτ a b hab hba
    exact mvn_aux ops h τ hτ a b hab hba
  · intro α ops h τ hτ e u v he huv hvu
    exact sim_aux ops h τ hτ e u v he huv hvu
  · intro α ops h τ hτ hn
    exact norm_aux ops h τ hτ hn
  · intro G eqDec c hc
    exact grp_aux G eqDec c hc
  · intro α ops h
    exact ⟨mat2_isQAlg ops h, fun τ₀ hτ => mat2_trace0 ops τ₀ hτ,
      fun τ hτ => mat2_cyclic ops h τ hτ, fun τ hτ hn => mat2_norm ops h τ hτ hn⟩
  · refine ⟨sphere_isQAlg, sphere_trace, sphere_cyclic, sphere_norm, bott_idem, triv_idem,
      bott_tr, triv_tr, bott_cyc, triv_cyc, bott_ne0, bott_ne1, ?_⟩
    rintro ⟨a, b, h1, h2, h3, h4⟩
    have := mvn_aux (mat2Ops sphereOps) (mat2_isQAlg _ sphere_isQAlg)
      (mat2Cyclic2 sphereCyclic2) (mat2_cyclic _ sphere_isQAlg _ sphere_cyclic) a b h1 h2
    rw [h3, h4, bott_cyc, triv_cyc] at this
    norm_num at this
