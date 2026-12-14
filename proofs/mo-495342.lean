import OMAStatements.S_mo_495342
import Mathlib.Logic.Equiv.Defs

namespace OMA.P_mo_495342

open OMA.S_mo_495342

section FieldAndValLemmas

theorem add_right_neg (K : ValuedField) (a : K.F) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm]
  exact K.add_left_neg a

theorem add_zero (K : ValuedField) (a : K.F) : K.add a K.zero = a := by
  rw [K.add_comm]
  exact K.zero_add a

theorem mul_one (K : ValuedField) (a : K.F) : K.mul a K.one = a := by
  rw [K.mul_comm]
  exact K.one_mul a

theorem right_distrib (K : ValuedField) (a b c : K.F) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem eq_of_add_eq_zero (K : ValuedField) {a b : K.F} (h : K.add a b = K.zero) :
    a = K.neg b := by
  have h1 := congrArg (fun z => K.add z (K.neg b)) h
  rw [K.add_assoc, add_right_neg, add_zero, K.zero_add] at h1
  exact h1

theorem add_cancel_left (K : ValuedField) {a b c : K.F} (h : K.add a b = K.add a c) :
    b = c := by
  have h1 := congrArg (fun z => K.add (K.neg a) z) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

theorem mul_zero (K : ValuedField) (a : K.F) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, add_zero]
  exact add_cancel_left K h

theorem zero_mul (K : ValuedField) (a : K.F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm]
  exact mul_zero K a

theorem neg_eq_neg_one_mul (K : ValuedField) (a : K.F) :
    K.neg a = K.mul (K.neg K.one) a := by
  symm
  apply eq_of_add_eq_zero K
  have h : K.add (K.mul (K.neg K.one) a) a = K.mul (K.add (K.neg K.one) K.one) a := by
    rw [right_distrib, K.one_mul]
  rw [h, K.add_left_neg, zero_mul]

theorem neg_neg (K : ValuedField) (a : K.F) : K.neg (K.neg a) = a := by
  symm
  apply eq_of_add_eq_zero K
  exact add_right_neg K a

theorem mul_neg (K : ValuedField) (a b : K.F) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply eq_of_add_eq_zero K
  rw [← K.left_distrib, K.add_left_neg, mul_zero]

theorem neg_mul (K : ValuedField) (a b : K.F) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, mul_neg, K.mul_comm]

theorem inv_mul_cancel (K : ValuedField) {a : K.F} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm]
  exact K.mul_inv_cancel a ha

theorem mul_ne_zero (K : ValuedField) {a b : K.F} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  intro h
  have h1 : K.mul (K.inv a) (K.mul a b) = K.mul (K.inv a) K.zero := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, inv_mul_cancel K ha, K.one_mul, mul_zero] at h1
  exact hb h1

theorem inv_ne_zero (K : ValuedField) {a : K.F} (ha : a ≠ K.zero) : K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact K.zero_ne_one h1

theorem neg_add (K : ValuedField) (a b : K.F) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply eq_of_add_eq_zero K
  rw [K.add_assoc, K.add_comm (K.neg b) (K.add a b), K.add_assoc a b (K.neg b),
      add_right_neg, add_zero, K.add_left_neg]

theorem v_one (K : ValuedField) : K.v K.one = some 0 := by
  have hne : K.one ≠ K.zero := fun h => K.zero_ne_one h.symm
  have hsome : ∃ q : Rat, K.v K.one = some q := by
    cases h : K.v K.one with
    | none => exact absurd ((K.v_eq_none_iff K.one).mp h) hne
    | some q => exact ⟨q, rfl⟩
  rcases hsome with ⟨q, hq⟩
  have hm := K.v_mul K.one K.one
  rw [K.one_mul, hq] at hm
  change some q = some (q + q) at hm
  injection hm with heq
  have hq0 : q = 0 := by
    have h1 := congrArg (· - q) heq.symm
    rw [Rat.add_sub_cancel, Rat.sub_self] at h1
    exact h1
  rw [hq, hq0]

theorem v_neg_one (K : ValuedField) : K.v (K.neg K.one) = some 0 := by
  have hne : K.neg K.one ≠ K.zero := by
    intro h
    have h1 : K.neg (K.neg K.one) = K.neg K.zero := congrArg K.neg h
    rw [neg_neg] at h1
    have h0 : K.zero = K.neg K.zero := eq_of_add_eq_zero K (K.zero_add K.zero)
    rw [← h0] at h1
    exact K.zero_ne_one h1.symm
  have hsome : ∃ q : Rat, K.v (K.neg K.one) = some q := by
    cases h : K.v (K.neg K.one) with
    | none => exact absurd ((K.v_eq_none_iff _).mp h) hne
    | some q => exact ⟨q, rfl⟩
  rcases hsome with ⟨q, hq⟩
  have hm := K.v_mul (K.neg K.one) (K.neg K.one)
  have hsq : K.mul (K.neg K.one) (K.neg K.one) = K.one := by
    rw [neg_mul, mul_neg, neg_neg, K.one_mul]
  rw [hsq, v_one, hq] at hm
  change some 0 = some (q + q) at hm
  injection hm with heq
  have hq0 : q = 0 := by
    have hsum : q + q = 0 := heq.symm
    if h1 : 0 < q then
      have hq : q < q + q := by
        have : q + 0 < q + q := Rat.add_lt_add_left.mpr h1
        rwa [Rat.add_zero] at this
      rw [hsum] at hq
      exact False.elim (Rat.not_le.mpr hq (Rat.le_of_lt h1))
    else if h2 : q < 0 then
      have hq : q + q < q := by
        have : q + q < q + 0 := Rat.add_lt_add_left.mpr h2
        rwa [Rat.add_zero] at this
      rw [hsum] at hq
      exact False.elim (Rat.not_le.mpr hq (Rat.le_of_lt h2))
    else
      exact Rat.le_antisymm (Rat.not_lt.mp h1) (Rat.not_lt.mp h2)
  rw [hq, hq0]

theorem v_neg (K : ValuedField) (a : K.F) : K.v (K.neg a) = K.v a := by
  rw [neg_eq_neg_one_mul, K.v_mul, v_neg_one]
  cases K.v a with
  | none => rfl
  | some q =>
    change some (0 + q) = some q
    rw [Rat.zero_add]

theorem v_inv (K : ValuedField) {a : K.F} (ha : a ≠ K.zero) {q : Rat}
    (hq : K.v a = some q) : K.v (K.inv a) = some (-q) := by
  have hne : K.inv a ≠ K.zero := inv_ne_zero K ha
  cases h : K.v (K.inv a) with
  | none => exact absurd ((K.v_eq_none_iff _).mp h) hne
  | some r =>
    have hm := K.v_mul a (K.inv a)
    rw [K.mul_inv_cancel a ha, v_one, hq, h] at hm
    change some 0 = some (q + r) at hm
    injection hm with heq
    have hr : r = -q := by
      have h1 := congrArg (fun z => -q + z) heq.symm
      rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add, Rat.add_zero] at h1
      exact h1
    rw [hr]

theorem leVal_refl (x : Option Rat) : leVal x x := by
  cases x with
  | none => trivial
  | some a => exact Rat.le_refl

theorem leVal_trans {x y z : Option Rat} (hxy : leVal x y) (hyz : leVal y z) : leVal x z := by
  cases x with
  | none =>
    cases y with
    | none =>
      cases z with
      | none => trivial
      | some _ => exact hyz
    | some _ => exact False.elim hxy
  | some a =>
    cases y with
    | none =>
      cases z with
      | none => trivial
      | some _ => exact False.elim hyz
    | some b =>
      cases z with
      | none => trivial
      | some c => exact Rat.le_trans hxy hyz

theorem leVal_minVal_left (x y : Option Rat) : leVal (minVal x y) x := by
  cases x with
  | none => trivial
  | some a =>
    cases y with
    | none => exact Rat.le_refl
    | some b =>
      change (if a ≤ b then a else b) ≤ a
      exact if h : a ≤ b then by rw [if_pos h]; exact Rat.le_refl
      else by rw [if_neg h]; exact Rat.le_of_lt (Rat.not_le.mp h)

theorem leVal_minVal_right (x y : Option Rat) : leVal (minVal x y) y := by
  cases x with
  | none => exact leVal_refl y
  | some a =>
    cases y with
    | none => trivial
    | some b =>
      change (if a ≤ b then a else b) ≤ b
      exact if h : a ≤ b then by rw [if_pos h]; exact h
      else by rw [if_neg h]; exact Rat.le_refl

theorem leVal_minVal_iff {z x y : Option Rat} :
    leVal z (minVal x y) ↔ leVal z x ∧ leVal z y := by
  constructor
  · intro h
    exact ⟨leVal_trans h (leVal_minVal_left x y), leVal_trans h (leVal_minVal_right x y)⟩
  · intro ⟨hx, hy⟩
    cases z with
    | none =>
      cases x with
      | none =>
        cases y with
        | none => trivial
        | some _ => exact hy
      | some _ => exact False.elim hx
    | some a =>
      cases x with
      | none => exact hy
      | some b =>
        cases y with
        | none => exact hx
        | some c =>
          change a ≤ (if b ≤ c then b else c)
          if h : b ≤ c then
            rw [if_pos h]; exact hx
          else
            rw [if_neg h]; exact hy

theorem leVal_addVal_left (K : ValuedField) (c a : K.F) (hc : inValRing K c) :
    leVal (K.v a) (K.v (K.mul c a)) := by
  rw [K.v_mul]
  cases hc_v : K.v c with
  | none =>
    cases K.v a <;> trivial
  | some qc =>
    unfold inValRing at hc
    rw [hc_v] at hc
    cases ha_v : K.v a with
    | none => trivial
    | some qa =>
      change qa ≤ qc + qa
      have h0 : 0 ≤ qc := hc
      have h1 : 0 + qa ≤ qc + qa := Rat.add_le_add_right.mpr h0
      simpa [Rat.zero_add] using h1

theorem inValRing_zero (K : ValuedField) : inValRing K K.zero := by
  unfold inValRing
  rw [K.v_zero]
  trivial

theorem inValRing_one (K : ValuedField) : inValRing K K.one := by
  unfold inValRing
  rw [v_one]
  exact Rat.le_refl

theorem inValRing_neg (K : ValuedField) {a : K.F} (ha : inValRing K a) :
    inValRing K (K.neg a) := by
  unfold inValRing at ha ⊢
  rw [v_neg]
  exact ha

theorem inValRing_add (K : ValuedField) {a b : K.F} (ha : inValRing K a) (hb : inValRing K b) :
    inValRing K (K.add a b) := by
  unfold inValRing at ha hb ⊢
  exact leVal_trans (leVal_minVal_iff.mpr ⟨ha, hb⟩) (K.v_add_ge a b)

theorem inValRing_mul (K : ValuedField) {a b : K.F} (ha : inValRing K a) (hb : inValRing K b) :
    inValRing K (K.mul a b) := by
  unfold inValRing at ha hb ⊢
  exact leVal_trans hb (leVal_addVal_left K a b ha)

end FieldAndValLemmas


section GeneralCounterexample

def pow2Rat : Nat → Rat
  | 0 => 1
  | n + 1 => pow2Rat n / 2

theorem one_add_one_rat : (1 : Rat) + 1 = 2 := by
  have h : ((1 : Int) : Rat) + ((1 : Int) : Rat) = ((1 + 1 : Int) : Rat) := (Rat.intCast_add 1 1).symm
  exact h

theorem half_pos : (0 : Rat) < 2⁻¹ :=
  Rat.inv_pos.mpr (by decide)

theorem half_le_one : (2 : Rat)⁻¹ ≤ 1 := by
  have h12 : (1 : Rat) ≤ 2 := by decide
  have hmul := Rat.mul_le_mul_of_nonneg_left h12 (Rat.le_of_lt half_pos)
  rw [Rat.mul_one, Rat.mul_comm, Rat.mul_inv_cancel _ (by decide)] at hmul
  exact hmul

theorem pow2Rat_pos (n : Nat) : 0 < pow2Rat n := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold pow2Rat
    rw [Rat.div_def]
    exact Rat.mul_pos ih half_pos

theorem pow2Rat_nonneg (n : Nat) : 0 ≤ pow2Rat n :=
  Rat.le_of_lt (pow2Rat_pos n)

theorem pow2Rat_antitone {m n : Nat} (h : m ≤ n) : pow2Rat n ≤ pow2Rat m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have hstep : pow2Rat (k + 1) ≤ pow2Rat k := by
      change pow2Rat k / 2 ≤ pow2Rat k
      rw [Rat.div_def]
      have hmul := Rat.mul_le_mul_of_nonneg_left half_le_one (pow2Rat_nonneg k)
      rwa [Rat.mul_one] at hmul
    exact @Rat.le_trans (pow2Rat (k + 1)) (pow2Rat k) (pow2Rat m) hstep ih

theorem x_ne_zero (K : ValuedField) (D : CounterexampleData K) (n : Nat) :
    D.x n ≠ K.zero := by
  induction n with
  | zero => exact D.x0_ne
  | succ n ih =>
    intro h
    have hsq := D.x_sq n
    rw [h, mul_zero] at hsq
    exact ih hsq.symm

theorem rat_eq_neg_half_of_add {q r : Rat} (h : q + q = -r) : q = -(r / 2) := by
  have h1 : (q + r / 2) + (q + r / 2) = 0 := by
    have ha : (q + r / 2) + (q + r / 2) = (q + q) + (r / 2 + r / 2) := by
      rw [Rat.add_assoc, ← Rat.add_assoc (r / 2) q (r / 2), Rat.add_comm (r / 2) q,
          Rat.add_assoc q (r / 2) (r / 2), ← Rat.add_assoc]
    have hb : r / 2 + r / 2 = r := by
      rw [Rat.div_def, ← Rat.mul_add]
      have h2inv : (2 : Rat)⁻¹ + 2⁻¹ = 1 := by
        rw [← Rat.one_mul (2 : Rat)⁻¹, ← Rat.add_mul, one_add_one_rat,
            Rat.mul_inv_cancel _ (by decide)]
      rw [h2inv, Rat.mul_one]
    rw [ha, h, hb, Rat.neg_add_cancel]
  have h0 : q + r / 2 = 0 := by
    let s := q + r / 2
    change s = 0
    change s + s = 0 at h1
    if hp : 0 < s then
      have hq : s < s + s := by
        have : s + 0 < s + s := Rat.add_lt_add_left.mpr hp
        rwa [Rat.add_zero] at this
      rw [h1] at hq
      exact False.elim (Rat.not_le.mpr hq (Rat.le_of_lt hp))
    else if hn : s < 0 then
      have hq : s + s < s := by
        have : s + s < s + 0 := Rat.add_lt_add_left.mpr hn
        rwa [Rat.add_zero] at this
      rw [h1] at hq
      exact False.elim (Rat.not_le.mpr hq (Rat.le_of_lt hn))
    else
      exact Rat.le_antisymm (Rat.not_lt.mp hp) (Rat.not_lt.mp hn)
  have h2 := congrArg (· - r / 2) h0
  rw [Rat.add_sub_cancel, Rat.sub_eq_add_neg, Rat.zero_add] at h2
  exact h2

theorem v_x (K : ValuedField) (D : CounterexampleData K) (n : Nat) :
    K.v (D.x n) = some (-pow2Rat n) := by
  induction n with
  | zero => exact D.v_x0
  | succ n ih =>
    have hne := x_ne_zero K D (n + 1)
    cases h : K.v (D.x (n + 1)) with
    | none => exact absurd ((K.v_eq_none_iff _).mp h) hne
    | some q =>
      have hm := K.v_mul (D.x (n + 1)) (D.x (n + 1))
      rw [D.x_sq n, ih, h] at hm
      change some (-pow2Rat n) = some (q + q) at hm
      injection hm with heq
      have hq := rat_eq_neg_half_of_add heq.symm
      rw [hq]
      rfl

theorem v_inv_x (K : ValuedField) (D : CounterexampleData K) (n : Nat) :
    K.v (K.inv (D.x n)) = some (pow2Rat n) := by
  have h := v_inv K (x_ne_zero K D n) (v_x K D n)
  rw [Rat.neg_neg] at h
  exact h

theorem inValRing_inv_x (K : ValuedField) (D : CounterexampleData K) (n : Nat) :
    inValRing K (K.inv (D.x n)) := by
  unfold inValRing
  rw [v_inv_x]
  exact pow2Rat_nonneg n

theorem linComb_two (K : ValuedField) (u v : Vec2 K) (c : Fin 2 → K.F) :
    linComb K [u, v] c = add2 K (smul2 K (c 0) u) (smul2 K (c 1) v) := by
  unfold linComb
  have h1 : linComb K [v] (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
      add2 K (smul2 K (c 1) v) (K.zero, K.zero) := rfl
  rw [h1]
  unfold add2 smul2
  rw [add_zero, add_zero]
  rfl

theorem isLattice_base (K : ValuedField) (D : CounterexampleData K) :
    IsLattice K (baseLattice K D.x) := by
  refine ⟨[(K.inv (D.x 0), K.zero), (K.zero, K.one)], ?_, fun w => Iff.rfl⟩
  intro ⟨a, b⟩
  refine ⟨fun i => if i.val = 0 then K.mul a (D.x 0) else b, ?_⟩
  rw [linComb_two]
  unfold add2 smul2
  dsimp
  rw [K.mul_assoc, K.mul_inv_cancel (D.x 0) D.x0_ne, mul_one, mul_zero,
      mul_zero, mul_one, add_zero, K.zero_add]

theorem isLattice_chain (K : ValuedField) (D : CounterexampleData K) (n : Nat) :
    IsLattice K (chainLattice K D.x n) := by
  refine ⟨[(K.zero, D.x n), (K.one, sumK K n D.x)], ?_, fun w => Iff.rfl⟩
  intro ⟨a, b⟩
  refine ⟨fun i => if i.val = 0 then K.mul (K.add b (K.neg (K.mul a (sumK K n D.x)))) (K.inv (D.x n)) else a, ?_⟩
  rw [linComb_two]
  unfold add2 smul2
  dsimp
  rw [mul_zero, mul_one, K.zero_add, K.mul_assoc, inv_mul_cancel K (x_ne_zero K D n), mul_one,
      K.add_assoc, K.add_comm (K.neg (K.mul a (sumK K n D.x))), add_right_neg, add_zero]

theorem chainLattice_succ (K : ValuedField) (D : CounterexampleData K) (n : Nat)
    (w : Vec2 K) (hw : chainLattice K D.x (n + 1) w) :
    chainLattice K D.x n w := by
  rcases hw with ⟨c, hc, hweq⟩
  let c0 := c 0
  let c1 := c 1
  refine ⟨fun i => if i.val = 0 then K.add (K.mul c0 (K.inv (D.x (n + 1)))) c1 else c1, ?_, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ => exact inValRing_add K (inValRing_mul K (hc 0) (inValRing_inv_x K D (n + 1))) (hc 1)
    | ⟨1, _⟩ => exact hc 1
  · rw [hweq, linComb_two, linComb_two]
    unfold add2 smul2
    dsimp
    congr 1
    · simp only [mul_zero, mul_one]
      rfl
    · have hinv : K.mul (K.mul c0 (K.inv (D.x (n + 1)))) (D.x n) = K.mul c0 (D.x (n + 1)) := by
        rw [← D.x_sq n, K.mul_assoc c0 (K.inv (D.x (n + 1))) (K.mul (D.x (n + 1)) (D.x (n + 1))),
            ← K.mul_assoc (K.inv (D.x (n + 1))) (D.x (n + 1)) (D.x (n + 1)),
            inv_mul_cancel K (x_ne_zero K D (n + 1)), K.one_mul]
      have hsum : sumK K (n + 1) D.x = K.add (sumK K n D.x) (D.x n) := rfl
      rw [hsum, K.left_distrib, right_distrib, hinv, K.add_assoc, K.add_comm (K.mul c1 (sumK K n D.x)) (K.mul c1 (D.x n))]

theorem chainLattice_le (K : ValuedField) (D : CounterexampleData K) {m n : Nat} (h : m ≤ n)
    (w : Vec2 K) (hw : chainLattice K D.x n w) :
    chainLattice K D.x m w := by
  induction h with
  | refl => exact hw
  | @step k _ ih => exact ih (chainLattice_succ K D k w hw)

theorem v_sumK_tail (K : ValuedField) (D : CounterexampleData K) (m k : Nat) :
    leVal (K.v (D.x m)) (K.v (K.add (sumK K (m + k) D.x) (K.neg (sumK K m D.x)))) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, add_right_neg, K.v_zero]
    trivial
  | succ k ih =>
    have hsum : sumK K (m + (k + 1)) D.x = K.add (sumK K (m + k) D.x) (D.x (m + k)) := rfl
    rw [hsum, K.add_assoc, K.add_comm (D.x (m + k)) (K.neg (sumK K m D.x)), ← K.add_assoc]
    have hxmk : leVal (K.v (D.x m)) (K.v (D.x (m + k))) := by
      rw [v_x, v_x]
      exact Rat.neg_le_neg (pow2Rat_antitone (Nat.le_add_right m k))
    exact leVal_trans (leVal_minVal_iff.mpr ⟨ih, hxmk⟩) (K.v_add_ge _ _)

theorem v_sumK_ge (K : ValuedField) (D : CounterexampleData K) (n : Nat) :
    leVal (K.v (D.x 0)) (K.v (sumK K n D.x)) := by
  have h := v_sumK_tail K D 0 n
  have h0 : sumK K 0 D.x = K.zero := rfl
  have hn : K.neg K.zero = K.zero := (eq_of_add_eq_zero K (K.zero_add K.zero)).symm
  rw [Nat.zero_add, h0, hn, add_zero] at h
  exact h

theorem baseLattice_subset_chain (K : ValuedField) (D : CounterexampleData K) (n : Nat)
    (w : Vec2 K) (hw : baseLattice K D.x w) :
    chainLattice K D.x n w := by
  rcases hw with ⟨c, hc, hweq⟩
  let c0 := c 0
  let c1 := c 1
  let d0 := K.add (K.mul c1 (K.inv (D.x n)))
    (K.neg (K.mul c0 (K.mul (K.inv (D.x 0)) (K.mul (sumK K n D.x) (K.inv (D.x n))))))
  let d1 := K.mul c0 (K.inv (D.x 0))
  refine ⟨fun i => if i.val = 0 then d0 else d1, ?_, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ =>
      have h1 : inValRing K (K.mul c1 (K.inv (D.x n))) :=
        inValRing_mul K (hc 1) (inValRing_inv_x K D n)
      have h2a : inValRing K (K.mul (K.inv (D.x 0)) (sumK K n D.x)) := by
        unfold inValRing
        rw [K.v_mul, v_inv_x]
        have hs := v_sumK_ge K D n
        rw [D.v_x0] at hs
        cases hv : K.v (sumK K n D.x) with
        | none => trivial
        | some q =>
          rw [hv] at hs
          change (-1 : Rat) ≤ q at hs
          change (0 : Rat) ≤ pow2Rat 0 + q
          have hp0 : pow2Rat 0 = 1 := rfl
          rw [hp0]
          have hadd : (1 : Rat) + (-1) ≤ 1 + q := Rat.add_le_add_left.mpr hs
          rwa [Rat.add_neg_cancel] at hadd
      have h2b : inValRing K (K.mul (K.mul (K.inv (D.x 0)) (sumK K n D.x)) (K.inv (D.x n))) :=
        inValRing_mul K h2a (inValRing_inv_x K D n)
      have h2c : inValRing K (K.mul (K.inv (D.x 0)) (K.mul (sumK K n D.x) (K.inv (D.x n)))) := by
        rwa [← K.mul_assoc]
      exact inValRing_add K h1 (inValRing_neg K (inValRing_mul K (hc 0) h2c))
    | ⟨1, _⟩ =>
      exact inValRing_mul K (hc 0) (inValRing_inv_x K D 0)
  · rw [hweq, linComb_two, linComb_two]
    unfold add2 smul2
    dsimp [d0, d1]
    congr 1
    · rw [mul_zero, mul_zero, mul_one, add_zero, K.zero_add]
    · rw [mul_zero, mul_one, K.zero_add, right_distrib, neg_mul]
      have h1 : K.mul (K.mul c1 (K.inv (D.x n))) (D.x n) = c1 := by
        rw [K.mul_assoc, inv_mul_cancel K (x_ne_zero K D n), mul_one]
      have h2 : K.mul (K.mul c0 (K.mul (K.inv (D.x 0)) (K.mul (sumK K n D.x) (K.inv (D.x n))))) (D.x n) =
          K.mul (K.mul c0 (K.inv (D.x 0))) (sumK K n D.x) := by
        rw [K.mul_assoc c0, K.mul_assoc (K.inv (D.x 0)), K.mul_assoc (sumK K n D.x),
            inv_mul_cancel K (x_ne_zero K D n), mul_one, ← K.mul_assoc c0]
      rw [h1, h2, K.add_assoc, K.add_comm (K.neg (K.mul (K.mul c0 (K.inv (D.x 0))) (sumK K n D.x))),
          add_right_neg, add_zero]

theorem witness_in_chainIntersection (K : ValuedField) (D : CounterexampleData K) (m : Nat) :
    chainIntersection K D.x (K.inv (D.x m), K.mul (K.inv (D.x m)) (sumK K m D.x)) := by
  intro n
  if hnm : n ≤ m then
    apply chainLattice_le K D hnm
    refine ⟨fun i => if i.val = 0 then K.zero else K.inv (D.x m), ?_, ?_⟩
    · intro i
      match i with
      | ⟨0, _⟩ => exact inValRing_zero K
      | ⟨1, _⟩ => exact inValRing_inv_x K D m
    · rw [linComb_two]
      unfold add2 smul2
      dsimp
      rw [zero_mul, zero_mul, K.zero_add, K.zero_add, mul_one]
  else
    have hmn : m ≤ n := Nat.le_of_not_ge hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    let tail := K.add (sumK K (m + k) D.x) (K.neg (sumK K m D.x))
    let coeff0 := K.neg (K.mul (K.inv (D.x m)) (K.mul tail (K.inv (D.x (m + k)))))
    refine ⟨fun i => if i.val = 0 then coeff0 else K.inv (D.x m), ?_, ?_⟩
    · intro i
      match i with
      | ⟨0, _⟩ =>
        apply inValRing_neg K
        have htail : inValRing K (K.mul (K.inv (D.x m)) tail) := by
          unfold inValRing
          rw [K.v_mul, v_inv_x]
          have hs := v_sumK_tail K D m k
          rw [v_x] at hs
          cases hv : K.v tail with
          | none => trivial
          | some q =>
            rw [hv] at hs
            change -pow2Rat m ≤ q at hs
            change (0 : Rat) ≤ pow2Rat m + q
            have hadd : pow2Rat m + (-pow2Rat m) ≤ pow2Rat m + q := Rat.add_le_add_left.mpr hs
            rwa [Rat.add_neg_cancel] at hadd
        have hmul := inValRing_mul K htail (inValRing_inv_x K D (m + k))
        rwa [← K.mul_assoc]
      | ⟨1, _⟩ => exact inValRing_inv_x K D m
    · rw [linComb_two]
      unfold add2 smul2
      dsimp [coeff0, tail]
      congr 1
      · rw [mul_zero, mul_one, K.zero_add]
      · rw [neg_mul, K.mul_assoc (K.inv (D.x m)), K.mul_assoc tail,
            inv_mul_cancel K (x_ne_zero K D (m + k)), mul_one,
            K.left_distrib, mul_neg, neg_add, neg_neg,
            K.add_assoc, K.add_comm (K.mul (K.inv (D.x m)) (sumK K m D.x)),
            ← K.add_assoc, K.add_left_neg, K.zero_add]

def minFirstVal (K : ValuedField) : List (Vec2 K) → Option Rat
  | [] => none
  | g :: gs => minVal (K.v g.1) (minFirstVal K gs)

theorem minFirstVal_le_of_mem (K : ValuedField) (gens : List (Vec2 K))
    (c : Fin gens.length → K.F) (hc : ∀ i, inValRing K (c i)) :
    leVal (minFirstVal K gens) (K.v (linComb K gens c).1) := by
  induction gens with
  | nil =>
    unfold linComb minFirstVal
    rw [K.v_zero]
    trivial
  | cons g gs ih =>
    unfold linComb minFirstVal
    dsimp [add2, smul2]
    have h1 : leVal (minVal (K.v g.1) (minFirstVal K gs)) (K.v (K.mul (c ⟨0, Nat.zero_lt_succ gs.length⟩) g.1)) :=
      leVal_trans (leVal_minVal_left _ _) (leVal_addVal_left K _ _ (hc ⟨0, Nat.zero_lt_succ gs.length⟩))
    have h2 : leVal (minVal (K.v g.1) (minFirstVal K gs))
        (K.v (linComb K gs (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).1) :=
      leVal_trans (leVal_minVal_right _ _)
        (ih (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => hc _))
    exact leVal_trans (leVal_minVal_iff.mpr ⟨h1, h2⟩) (K.v_add_ge _ _)

theorem zero_le_minFirstVal_of_chain0 (K : ValuedField) (D : CounterexampleData K)
    (gens : List (Vec2 K)) (hg : ∀ g ∈ gens, chainLattice K D.x 0 g) :
    leVal (some 0) (minFirstVal K gens) := by
  induction gens with
  | nil =>
    unfold minFirstVal
    trivial
  | cons g gs ih =>
    unfold minFirstVal
    apply leVal_minVal_iff.mpr
    constructor
    · have hg0 := hg g (List.Mem.head gs)
      rcases hg0 with ⟨c, hc, hgeq⟩
      have hfst : g.1 = c 1 := by
        have := congrArg Prod.fst hgeq
        rw [linComb_two] at this
        dsimp [add2, smul2] at this
        rwa [mul_zero, mul_one, K.zero_add] at this
      rw [hfst]
      exact hc 1
    · exact ih (fun x hx => hg x (List.Mem.tail g hx))

theorem mem_of_minFirstVal_eq_some (K : ValuedField) (gens : List (Vec2 K)) (q : Rat)
    (h : minFirstVal K gens = some q) :
    ∃ g ∈ gens, K.v g.1 = some q := by
  induction gens with
  | nil =>
    unfold minFirstVal at h
    contradiction
  | cons g gs ih =>
    unfold minFirstVal at h
    cases hv : K.v g.1 with
    | none =>
      rw [hv] at h
      change minFirstVal K gs = some q at h
      obtain ⟨g', hg', hvg'⟩ := ih h
      exact ⟨g', List.Mem.tail g hg', hvg'⟩
    | some a =>
      rw [hv] at h
      cases hgs : minFirstVal K gs with
      | none =>
        rw [hgs] at h
        change some a = some q at h
        injection h with ha
        exact ⟨g, List.Mem.head gs, by rw [hv, ha]⟩
      | some b =>
        rw [hgs] at h
        change some (if a ≤ b then a else b) = some q at h
        injection h with hab
        if hle : a ≤ b then
          rw [if_pos hle] at hab
          exact ⟨g, List.Mem.head gs, by rw [hv, hab]⟩
        else
          rw [if_neg hle] at hab
          obtain ⟨g', hg', hvg'⟩ := ih (by rw [hgs, hab])
          exact ⟨g', List.Mem.tail g hg', hvg'⟩

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega

theorem pow2Rat_mul_two_pow (n : Nat) : pow2Rat n * ((2 ^ n : Nat) : Rat) = 1 := by
  induction n with
  | zero =>
    change (1 : Rat) * 1 = 1
    exact Rat.mul_one 1
  | succ n ih =>
    unfold pow2Rat
    rw [Rat.div_def, Nat.pow_succ]
    have hcast : ((2 ^ n * 2 : Nat) : Rat) = ((2 ^ n : Nat) : Rat) * 2 := by
      have : ((2 ^ n * 2 : Nat) : Int) = ((2 ^ n : Nat) : Int) * (2 : Int) := Int.natCast_mul _ _
      rw [← Rat.intCast_natCast, this, Rat.intCast_mul]
      rfl
    rw [hcast, Rat.mul_assoc (pow2Rat n) (2⁻¹), ← Rat.mul_assoc (2⁻¹) ((2 ^ n : Nat) : Rat) 2,
        Rat.mul_comm (2⁻¹) ((2 ^ n : Nat) : Rat), Rat.mul_assoc ((2 ^ n : Nat) : Rat) (2⁻¹) 2,
        Rat.inv_mul_cancel _ (by decide), Rat.mul_one, ih]

theorem rat_divInt_num_den (q : Rat) : Rat.divInt q.num q.den = q := by
  cases q with | mk' n d nz red =>
  dsimp [Rat.divInt, mkRat, Rat.normalize]
  have hg : n.natAbs.gcd d = 1 := red
  simp [nz, hg]

theorem rat_mul_den_eq_num (q : Rat) : q * ((q.den : Nat) : Rat) = (q.num : Rat) := by
  have h1 : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    rw [← Rat.divInt_eq_div, rat_divInt_num_den]
  have hden_ne : ((q.den : Int) : Rat) ≠ 0 := by
    intro h
    have hi := Rat.intCast_inj.mp h
    exact q.den_nz (Int.ofNat.inj hi)
  have h2 : q * ((q.den : Int) : Rat) = (q.num : Rat) := by
    have hq := congrArg (· * ((q.den : Int) : Rat)) h1
    rwa [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hden_ne, Rat.mul_one] at hq
  simpa [Rat.intCast_natCast] using h2

theorem pow2Rat_lt_of_pos (q : Rat) (hq : 0 < q) : ∃ m : Nat, pow2Rat m < q := by
  refine ⟨q.den, ?_⟩
  have hnum_pos : 0 < q.num := by
    have := (Rat.lt_iff 0 q).mp hq
    simpa using this
  have hnum_ge : (1 : Int) ≤ q.num := hnum_pos
  have hnum_rat : (1 : Rat) ≤ (q.num : Rat) :=
    (Rat.le_iff 1 (q.num : Rat)).mpr (by simpa using hnum_ge)
  have hden_pos : (0 : Rat) < ((q.den : Nat) : Rat) :=
    (Rat.lt_iff 0 ((q.den : Nat) : Rat)).mpr (by simpa using Nat.pos_of_ne_zero q.den_nz)
  have hm_lt : ((q.den : Nat) : Rat) < ((2 ^ q.den : Nat) : Rat) :=
    (Rat.lt_iff ((q.den : Nat) : Rat) ((2 ^ q.den : Nat) : Rat)).mpr
      (by simpa using Int.ofNat_lt.mpr (nat_lt_two_pow q.den))
  have hpow_pos := pow2Rat_pos q.den
  have h1 : pow2Rat q.den * ((q.den : Nat) : Rat) < pow2Rat q.den * ((2 ^ q.den : Nat) : Rat) := by
    rw [Rat.mul_comm (pow2Rat q.den), Rat.mul_comm (pow2Rat q.den)]
    exact Rat.mul_lt_mul_of_pos_right hm_lt hpow_pos
  rw [pow2Rat_mul_two_pow] at h1
  have h2' : pow2Rat q.den * ((q.den : Nat) : Rat) < q * ((q.den : Nat) : Rat) := by
    rw [rat_mul_den_eq_num]
    exact Rat.not_le.mp (fun hle => Rat.not_le.mpr h1 (Rat.le_trans hnum_rat hle))
  have h3 := Rat.mul_lt_mul_of_pos_right h2' (Rat.inv_pos.mpr hden_pos)
  have hden_ne : ((q.den : Nat) : Rat) ≠ 0 := by
    intro h
    exact Rat.lt_irrefl (h ▸ hden_pos)
  rwa [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_inv_cancel _ hden_ne, Rat.mul_one, Rat.mul_one] at h3

theorem mem_inOSpan (K : ValuedField) {gens : List (Vec2 K)} {g : Vec2 K} (hg : g ∈ gens) :
    InOSpan K gens g := by
  induction gens with
  | nil => cases hg
  | cons x xs ih =>
    cases hg with
    | head =>
      refine ⟨fun i => if i.val = 0 then K.one else K.zero, ?_, ?_⟩
      · intro i
        match i with
        | ⟨0, _⟩ => exact inValRing_one K
        | ⟨_ + 1, _⟩ => exact inValRing_zero K
      · unfold linComb
        have hrest : linComb K xs (fun _ => K.zero) = (K.zero, K.zero) := by
          clear ih
          induction xs with
          | nil => rfl
          | cons y ys ihy =>
            unfold linComb
            rw [ihy]
            unfold add2 smul2
            dsimp
            rw [zero_mul, zero_mul, K.zero_add]
        dsimp
        rw [hrest]
        unfold add2 smul2
        rw [K.one_mul, K.one_mul, add_zero, add_zero]
    | tail _ hmem =>
      obtain ⟨c, hc, hceq⟩ := ih hmem
      refine ⟨fun i => if h0 : i.val = 0 then K.zero else c ⟨i.val - 1, by have := i.isLt; dsimp at this; omega⟩, ?_, ?_⟩
      · intro i
        dsimp
        if h0 : i.val = 0 then
          rw [dif_pos h0]
          exact inValRing_zero K
        else
          rw [dif_neg h0]
          exact hc _
      · unfold linComb
        have htail : (fun i : Fin xs.length =>
            if h0 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (xs.length + 1)).val = 0 then K.zero
            else c ⟨(⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (xs.length + 1)).val - 1,
              by omega⟩) = c := by
          funext i
          simp
        rw [htail, ← hceq]
        unfold add2 smul2
        dsimp
        rw [zero_mul, zero_mul, K.zero_add, K.zero_add]

theorem not_fg_chainIntersection (K : ValuedField) (D : CounterexampleData K) :
    ¬ IsFinitelyGeneratedOModule K (chainIntersection K D.x) := by
  rintro ⟨gens, hgens⟩
  have hg0 : ∀ g ∈ gens, chainLattice K D.x 0 g :=
    fun g hg => (hgens g).mpr (mem_inOSpan K hg) 0
  have hge0 := zero_le_minFirstVal_of_chain0 K D gens hg0
  have hle_pow : ∀ m : Nat, leVal (minFirstVal K gens) (some (pow2Rat m)) := by
    intro m
    have hw := witness_in_chainIntersection K D m
    obtain ⟨c, hc, hceq⟩ := (hgens _).mp hw
    have hmin := minFirstVal_le_of_mem K gens c hc
    have hfst := congrArg Prod.fst hceq
    rw [← hfst, v_inv_x] at hmin
    exact hmin
  cases hmf : minFirstVal K gens with
  | none =>
    have h0 := hle_pow 0
    rw [hmf] at h0
    exact h0
  | some mu =>
    rw [hmf] at hge0
    change (0 : Rat) ≤ mu at hge0
    have hmu0 : mu = 0 := by
      if hpos : 0 < mu then
        obtain ⟨m, hm⟩ := pow2Rat_lt_of_pos mu hpos
        have hle := hle_pow m
        rw [hmf] at hle
        change mu ≤ pow2Rat m at hle
        exact False.elim (Rat.not_le.mpr hm hle)
      else
        exact Rat.le_antisymm (Rat.not_lt.mp hpos) hge0
    rw [hmu0] at hmf
    obtain ⟨g, hg, hvg⟩ := mem_of_minFirstVal_eq_some K gens 0 hmf
    have hg1_ne : g.1 ≠ K.zero := by
      intro hz
      rw [hz, K.v_zero] at hvg
      contradiction
    have hgi : chainIntersection K D.x g := (hgens g).mpr (mem_inOSpan K hg)
    let y := K.mul (K.inv g.1) g.2
    apply D.no_limit
    refine ⟨y, fun n => ?_⟩
    obtain ⟨c, hc, hceq⟩ := hgi n
    have hfst := congrArg Prod.fst hceq
    have hsnd := congrArg Prod.snd hceq
    rw [linComb_two] at hfst hsnd
    dsimp [add2, smul2] at hfst hsnd
    rw [mul_zero, mul_one, K.zero_add] at hfst
    have hy_eq : K.add y (K.neg (sumK K n D.x)) = K.mul (K.mul (K.inv g.1) (c 0)) (D.x n) := by
      have hg2 : g.2 = K.add (K.mul (c 0) (D.x n)) (K.mul g.1 (sumK K n D.x)) := by
        rwa [← hfst] at hsnd
      dsimp [y]
      rw [hg2, K.left_distrib, ← K.mul_assoc, ← K.mul_assoc (K.inv g.1) g.1,
          inv_mul_cancel K hg1_ne, K.one_mul, K.add_assoc, add_right_neg, add_zero]
    rw [hy_eq]
    have hinv_ring : inValRing K (K.inv g.1) := by
      unfold inValRing
      rw [v_inv K hg1_ne hvg, Rat.neg_zero]
      exact Rat.le_refl
    exact leVal_addVal_left K _ _ (inValRing_mul K hinv_ring (hc 0))

theorem mo_495342_general (K : ValuedField) (D : CounterexampleData K) :
    IsLattice K (baseLattice K D.x) ∧
    (∀ n, IsLattice K (chainLattice K D.x n)) ∧
    (∀ n w, chainLattice K D.x (n + 1) w → chainLattice K D.x n w) ∧
    (∀ w, baseLattice K D.x w → chainIntersection K D.x w) ∧
    IsBounded K (chainIntersection K D.x) ∧
    (∀ w, chainIntersection K D.x w ↔
      ∀ L, IsLattice K L → (∀ u, chainIntersection K D.x u → L u) → L w) ∧
    ¬ IsFinitelyGeneratedOModule K (chainIntersection K D.x) ∧
    ¬ IsLattice K (chainIntersection K D.x) := by
  refine ⟨isLattice_base K D, isLattice_chain K D, chainLattice_succ K D,
    fun w hw n => baseLattice_subset_chain K D n w hw,
    ⟨chainLattice K D.x 0, isLattice_chain K D 0, fun w hw => hw 0⟩,
    fun w => ⟨fun hw L _ hsub => hsub w hw, fun h n => h (chainLattice K D.x n) (isLattice_chain K D n) (fun u hu => hu n)⟩,
    not_fg_chainIntersection K D, ?_⟩
  rintro ⟨gens, _, hgens⟩
  exact not_fg_chainIntersection K D ⟨gens, hgens⟩

end GeneralCounterexample

section LaurentPoly

theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr hab (Rat.le_trans hbc hca))

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c :=
  rat_lt_of_lt_of_le hab (Rat.le_of_lt hbc)

def IsCanonPoly : List (Rat × Rat) → Prop
  | [] => True
  | [(_, c)] => c ≠ 0
  | (e1, c1) :: (e2, c2) :: rest =>
      c1 ≠ 0 ∧ e1 < e2 ∧ IsCanonPoly ((e2, c2) :: rest)

def IsCanonTail (e : Rat) : List (Rat × Rat) → Prop
  | [] => True
  | (e1, _) :: _ => e < e1

theorem canon_cons {e c : Rat} {rest : List (Rat × Rat)}
    (hc : c ≠ 0) (ht : IsCanonTail e rest) (hr : IsCanonPoly rest) :
    IsCanonPoly ((e, c) :: rest) := by
  cases rest with
  | nil => exact hc
  | cons t ts => exact ⟨hc, ht, hr⟩

theorem canon_tail {e c : Rat} {rest : List (Rat × Rat)}
    (h : IsCanonPoly ((e, c) :: rest)) : IsCanonPoly rest := by
  cases rest with
  | nil => trivial
  | cons t ts => exact h.2.2

theorem canon_head_ne {e c : Rat} {rest : List (Rat × Rat)}
    (h : IsCanonPoly ((e, c) :: rest)) : c ≠ 0 := by
  cases rest with
  | nil => exact h
  | cons t ts => exact h.1

theorem canon_head_tail {e c : Rat} {rest : List (Rat × Rat)}
    (h : IsCanonPoly ((e, c) :: rest)) : IsCanonTail e rest := by
  cases rest with
  | nil => trivial
  | cons t ts => exact h.2.1

theorem canon_tail_mono {a b : Rat} {rest : List (Rat × Rat)}
    (hab : a < b) (hb : IsCanonTail b rest) : IsCanonTail a rest := by
  cases rest with
  | nil => trivial
  | cons t ts => exact rat_lt_trans hab hb

def mergeAdd : List (Rat × Rat) → List (Rat × Rat) → List (Rat × Rat)
  | [], q => q
  | p, [] => p
  | (e1, c1) :: p', (e2, c2) :: q' =>
    if e1 < e2 then (e1, c1) :: mergeAdd p' ((e2, c2) :: q')
    else if e2 < e1 then (e2, c2) :: mergeAdd ((e1, c1) :: p') q'
    else
      let c := c1 + c2
      if c == 0 then mergeAdd p' q'
      else (e1, c) :: mergeAdd p' q'

theorem mergeAdd_canon_aux (p q : List (Rat × Rat))
    (hp : IsCanonPoly p) (hq : IsCanonPoly q) :
    IsCanonPoly (mergeAdd p q) ∧
    (∀ e, IsCanonTail e p → IsCanonTail e q → IsCanonTail e (mergeAdd p q)) := by
  match p, q with
  | [], q =>
    simp only [mergeAdd]
    exact And.intro hq (fun _ _ hqe => hqe)
  | (e1, c1) :: p', [] =>
    simp only [mergeAdd]
    exact And.intro hp (fun _ hpe _ => hpe)
  | (e1, c1) :: p', (e2, c2) :: q' =>
    have ih1 := mergeAdd_canon_aux p' ((e2, c2) :: q') (canon_tail hp) hq
    have ih2 := mergeAdd_canon_aux ((e1, c1) :: p') q' hp (canon_tail hq)
    have ih3 := mergeAdd_canon_aux p' q' (canon_tail hp) (canon_tail hq)
    unfold mergeAdd
    if h12 : e1 < e2 then
      rw [if_pos h12]
      refine ⟨canon_cons (canon_head_ne hp) (ih1.2 e1 (canon_head_tail hp) h12) ih1.1,
        fun e hpe _ => hpe⟩
    else if h21 : e2 < e1 then
      rw [if_neg h12, if_pos h21]
      refine ⟨canon_cons (canon_head_ne hq) (ih2.2 e2 h21 (canon_head_tail hq)) ih2.1,
        fun e _ hqe => hqe⟩
    else
      rw [if_neg h12, if_neg h21]
      dsimp
      have heq : e1 = e2 := Rat.le_antisymm (Rat.not_lt.mp h21) (Rat.not_lt.mp h12)
      if hc : (c1 + c2 == 0) = true then
        rw [if_pos hc]
        refine ⟨ih3.1, fun e hpe hqe => ?_⟩
        have htail1 : IsCanonTail e1 p' := canon_head_tail hp
        have htail2 : IsCanonTail e1 q' := by rw [heq]; exact canon_head_tail hq
        exact canon_tail_mono hpe (ih3.2 e1 htail1 htail2)
      else
        rw [if_neg hc]
        have hcne : c1 + c2 ≠ 0 := fun hz => hc (by simp [hz])
        have htail2 : IsCanonTail e1 q' := by rw [heq]; exact canon_head_tail hq
        refine ⟨canon_cons hcne (ih3.2 e1 (canon_head_tail hp) htail2) ih3.1,
          fun e hpe _ => hpe⟩
termination_by p.length + q.length

theorem mergeAdd_canon (p q : List (Rat × Rat)) (hp : IsCanonPoly p) (hq : IsCanonPoly q) :
    IsCanonPoly (mergeAdd p q) := (mergeAdd_canon_aux p q hp hq).1

def coeffRaw : List (Rat × Rat) → Rat → Rat
  | [], _ => 0
  | (e', c) :: rest, e => if e' == e then c + coeffRaw rest e else coeffRaw rest e

theorem coeffRaw_mergeAdd (p q : List (Rat × Rat)) (e : Rat) :
    coeffRaw (mergeAdd p q) e = coeffRaw p e + coeffRaw q e := by
  match p, q with
  | [], q =>
    simp [mergeAdd, coeffRaw, Rat.zero_add]
  | (e1, c1) :: p', [] =>
    simp [mergeAdd, coeffRaw, Rat.add_zero]
  | (e1, c1) :: p', (e2, c2) :: q' =>
    unfold mergeAdd
    if h12 : e1 < e2 then
      rw [if_pos h12]
      simp only [coeffRaw]
      rw [coeffRaw_mergeAdd p' ((e2, c2) :: q') e]
      simp only [coeffRaw]
      if h1e : (e1 == e) = true then
        rw [if_pos h1e, if_pos h1e, Rat.add_assoc]
      else
        rw [if_neg h1e, if_neg h1e]
    else if h21 : e2 < e1 then
      rw [if_neg h12, if_pos h21]
      simp only [coeffRaw]
      rw [coeffRaw_mergeAdd ((e1, c1) :: p') q' e]
      simp only [coeffRaw]
      if h2e : (e2 == e) = true then
        rw [if_pos h2e, if_pos h2e, ← Rat.add_assoc,
            Rat.add_comm c2 (if (e1 == e) = true then c1 + coeffRaw p' e else coeffRaw p' e),
            Rat.add_assoc]
      else
        rw [if_neg h2e, if_neg h2e]
    else
      rw [if_neg h12, if_neg h21]
      dsimp
      have heq : e1 = e2 := Rat.le_antisymm (Rat.not_lt.mp h21) (Rat.not_lt.mp h12)
      if hc : (c1 + c2 == 0) = true then
        rw [if_pos hc]
        rw [coeffRaw_mergeAdd p' q' e]
        have hc0 : c1 + c2 = 0 := by simpa using hc
        dsimp [coeffRaw]
        rw [← heq]
        if h1e : (e1 == e) = true then
          rw [if_pos h1e, if_pos h1e]
          rw [Rat.add_assoc, ← Rat.add_assoc (coeffRaw p' e) c2, Rat.add_comm (coeffRaw p' e) c2,
              Rat.add_assoc c2 (coeffRaw p' e), ← Rat.add_assoc c1 c2, hc0, Rat.zero_add]
        else
          rw [if_neg h1e, if_neg h1e]
      else
        rw [if_neg hc]
        dsimp [coeffRaw]
        rw [coeffRaw_mergeAdd p' q' e, ← heq]
        if h1e : (e1 == e) = true then
          rw [if_pos h1e, if_pos h1e, if_pos h1e]
          rw [Rat.add_assoc, Rat.add_assoc, ← Rat.add_assoc c2 (coeffRaw p' e),
              Rat.add_comm c2 (coeffRaw p' e), Rat.add_assoc (coeffRaw p' e) c2]
        else
          rw [if_neg h1e, if_neg h1e, if_neg h1e]
termination_by p.length + q.length

theorem coeffRaw_eq_zero_of_tail {a : Rat} {p : List (Rat × Rat)}
    (hp : IsCanonPoly p) (ht : IsCanonTail a p) {e : Rat} (he : e ≤ a) :
    coeffRaw p e = 0 := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨e1, c1⟩
    unfold coeffRaw
    have he1 : ¬ (e1 == e) = true := by
      intro hbeq
      have heq : e1 = e := by simpa using hbeq
      rw [heq] at ht
      exact Rat.not_le.mpr ht he
    rw [if_neg he1]
    exact ih (canon_tail hp) (canon_tail_mono ht (canon_head_tail hp))

theorem coeffRaw_head {e c : Rat} {rest : List (Rat × Rat)}
    (hp : IsCanonPoly ((e, c) :: rest)) :
    coeffRaw ((e, c) :: rest) e = c := by
  unfold coeffRaw
  have he : (e == e) = true := by simp
  rw [if_pos he, coeffRaw_eq_zero_of_tail (canon_tail hp) (canon_head_tail hp) Rat.le_refl, Rat.add_zero]

theorem canon_ext {p q : List (Rat × Rat)} (hp : IsCanonPoly p) (hq : IsCanonPoly q)
    (h : ∀ e, coeffRaw p e = coeffRaw q e) : p = q := by
  match p, q with
  | [], [] => rfl
  | [], (e2, c2) :: q' =>
    have h2 := h e2
    rw [coeffRaw_head hq] at h2
    exact False.elim (canon_head_ne hq h2.symm)
  | (e1, c1) :: p', [] =>
    have h1 := h e1
    rw [coeffRaw_head hp] at h1
    exact False.elim (canon_head_ne hp h1)
  | (e1, c1) :: p', (e2, c2) :: q' =>
    if h12 : e1 < e2 then
      have h1 := h e1
      rw [coeffRaw_head hp, coeffRaw_eq_zero_of_tail hq h12 Rat.le_refl] at h1
      exact False.elim (canon_head_ne hp h1)
    else if h21 : e2 < e1 then
      have h2 := h e2
      rw [coeffRaw_head hq, coeffRaw_eq_zero_of_tail hp h21 Rat.le_refl] at h2
      exact False.elim (canon_head_ne hq h2.symm)
    else
      have heq : e1 = e2 := Rat.le_antisymm (Rat.not_lt.mp h21) (Rat.not_lt.mp h12)
      subst heq
      have h1 := h e1
      rw [coeffRaw_head hp, coeffRaw_head hq] at h1
      subst h1
      congr 1
      apply canon_ext (canon_tail hp) (canon_tail hq)
      intro e
      have he := h e
      unfold coeffRaw at he
      if h1e : (e1 == e) = true then
        have he1 : e1 = e := by simpa using h1e
        subst he1
        rw [coeffRaw_eq_zero_of_tail (canon_tail hp) (canon_head_tail hp) Rat.le_refl,
            coeffRaw_eq_zero_of_tail (canon_tail hq) (canon_head_tail hq) Rat.le_refl]
      else
        simpa [h1e] using he


def negRaw (p : List (Rat × Rat)) : List (Rat × Rat) :=
  p.map (fun t => (t.1, -t.2))

theorem negRaw_canon_aux (p : List (Rat × Rat)) (hp : IsCanonPoly p) :
    IsCanonPoly (negRaw p) ∧ (∀ e, IsCanonTail e p → IsCanonTail e (negRaw p)) := by
  induction p with
  | nil => exact ⟨trivial, fun _ _ => trivial⟩
  | cons x xs ih =>
    rcases x with ⟨e1, c1⟩
    have ih' := ih (canon_tail hp)
    have hc1 : -c1 ≠ 0 := by
      intro h
      have h1 := congrArg (- ·) h
      rw [Rat.neg_neg, Rat.neg_zero] at h1
      exact canon_head_ne hp h1
    refine ⟨canon_cons hc1 (ih'.2 e1 (canon_head_tail hp)) ih'.1, fun e he => he⟩

theorem coeffRaw_negRaw (p : List (Rat × Rat)) (e : Rat) :
    coeffRaw (negRaw p) e = -coeffRaw p e := by
  induction p with
  | nil =>
    change 0 = -(0 : Rat)
    rw [Rat.neg_zero]
  | cons x xs ih =>
    rcases x with ⟨e1, c1⟩
    simp only [negRaw, List.map_cons, coeffRaw] at ih ⊢
    if h : (e1 == e) = true then
      rw [if_pos h, if_pos h, ih, Rat.neg_add]
    else
      rw [if_neg h, if_neg h, ih]

def mulTermRaw (t : Rat × Rat) (q : List (Rat × Rat)) : List (Rat × Rat) :=
  if t.2 == 0 then [] else q.map (fun s => (t.1 + s.1, t.2 * s.2))

theorem mulTermRaw_canon_aux (t : Rat × Rat) (q : List (Rat × Rat)) (hq : IsCanonPoly q) :
    IsCanonPoly (mulTermRaw t q) ∧
    (∀ e, IsCanonTail e q → IsCanonTail (t.1 + e) (mulTermRaw t q)) := by
  unfold mulTermRaw
  if ht : (t.2 == 0) = true then
    rw [if_pos ht]
    exact ⟨trivial, fun _ _ => trivial⟩
  else
    rw [if_neg ht]
    have htne : t.2 ≠ 0 := fun h => ht (by simp [h])
    induction q with
    | nil => exact ⟨trivial, fun _ _ => trivial⟩
    | cons s ss ih =>
      rcases s with ⟨e2, c2⟩
      have ih' := ih (canon_tail hq)
      have hc : t.2 * c2 ≠ 0 := fun hmul => (canon_head_ne hq) (by
        have h := congrArg (t.2⁻¹ * ·) hmul
        rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ htne, Rat.one_mul, Rat.mul_zero] at h)
      have htail : IsCanonTail (t.1 + e2) (List.map (fun s => (t.1 + s.1, t.2 * s.2)) ss) :=
        ih'.2 e2 (canon_head_tail hq)
      refine ⟨canon_cons hc htail ih'.1, fun e he => ?_⟩
      change t.1 + e < t.1 + e2
      exact Rat.add_lt_add_left.mpr he

theorem coeffRaw_mulTermRaw (t : Rat × Rat) (q : List (Rat × Rat)) (e : Rat) :
    coeffRaw (mulTermRaw t q) e = t.2 * coeffRaw q (e - t.1) := by
  unfold mulTermRaw
  if ht : (t.2 == 0) = true then
    rw [if_pos ht]
    have ht0 : t.2 = 0 := by simpa using ht
    rw [ht0, Rat.zero_mul]
    rfl
  else
    rw [if_neg ht]
    induction q with
    | nil =>
      change 0 = t.2 * 0
      rw [Rat.mul_zero]
    | cons s ss ih =>
      rcases s with ⟨e2, c2⟩
      simp only [List.map_cons, coeffRaw]
      have heq : (t.1 + e2 == e) = (e2 == e - t.1) := by
        cases h1 : (t.1 + e2 == e) <;> cases h2 : (e2 == e - t.1)
        · rfl
        · have h2' : e2 = e - t.1 := by simpa using h2
          have h1' : t.1 + e2 = e := by rw [h2', Rat.add_comm t.1, Rat.sub_add_cancel]
          have : (t.1 + e2 == e) = true := by simp [h1']
          rw [this] at h1; contradiction
        · have h1' : t.1 + e2 = e := by simpa using h1
          have h2' : e2 = e - t.1 := by
            have := congrArg (· - t.1) h1'
            rwa [Rat.add_comm t.1 e2, Rat.add_sub_cancel] at this
          have : (e2 == e - t.1) = true := by simp [h2']
          rw [this] at h2; contradiction
        · rfl
      rw [heq]
      if h2 : (e2 == e - t.1) = true then
        rw [if_pos h2, if_pos h2, ih, Rat.mul_add]
      else
        rw [if_neg h2, if_neg h2, ih]

def mulRaw (p q : List (Rat × Rat)) : List (Rat × Rat) :=
  p.foldr (fun t acc => mergeAdd (mulTermRaw t q) acc) []

theorem mulRaw_canon (p q : List (Rat × Rat)) (hq : IsCanonPoly q) :
    IsCanonPoly (mulRaw p q) := by
  induction p with
  | nil => exact trivial
  | cons t ts ih =>
    exact mergeAdd_canon _ _ (mulTermRaw_canon_aux t q hq).1 ih

theorem coeffRaw_mulRaw (p q : List (Rat × Rat)) (e : Rat) :
    coeffRaw (mulRaw p q) e = p.foldr (fun t acc => t.2 * coeffRaw q (e - t.1) + acc) 0 := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change coeffRaw (mergeAdd (mulTermRaw t q) (mulRaw ts q)) e = _
    rw [coeffRaw_mergeAdd, coeffRaw_mulTermRaw, ih]
    rfl

theorem foldr_add_linear (p : List (Rat × Rat)) (f g : Rat × Rat → Rat) :
    p.foldr (fun t acc => f t + g t + acc) 0 =
      p.foldr (fun t acc => f t + acc) 0 + p.foldr (fun t acc => g t + acc) 0 := by
  induction p with
  | nil =>
    change 0 = (0 : Rat) + 0
    rw [Rat.add_zero]
  | cons t ts ih =>
    simp only [List.foldr_cons, ih]
    rw [Rat.add_assoc, Rat.add_assoc (f t), ← Rat.add_assoc (g t),
        Rat.add_comm (g t) (ts.foldr (fun t acc => f t + acc) 0),
        Rat.add_assoc (ts.foldr (fun t acc => f t + acc) 0) (g t), ← Rat.add_assoc (f t)]

theorem foldr_mul_left (p : List (Rat × Rat)) (c : Rat) (f : Rat × Rat → Rat) :
    c * p.foldr (fun t acc => f t + acc) 0 = p.foldr (fun t acc => c * f t + acc) 0 := by
  induction p with
  | nil => exact Rat.mul_zero c
  | cons t ts ih =>
    simp only [List.foldr_cons, Rat.mul_add, ih]

theorem foldr_swap (p q : List (Rat × Rat)) (f : Rat × Rat → Rat × Rat → Rat) :
    p.foldr (fun t acc => q.foldr (fun s acc2 => f t s + acc2) 0 + acc) 0 =
      q.foldr (fun s acc2 => p.foldr (fun t acc => f t s + acc) 0 + acc2) 0 := by
  induction p with
  | nil =>
    induction q with
    | nil => rfl
    | cons s ss ihq =>
      simp only [List.foldr_nil, List.foldr_cons, Rat.zero_add] at ihq ⊢
      exact ihq
  | cons t ts ihp =>
    simp only [List.foldr_cons, ihp]
    rw [← foldr_add_linear]

theorem mul_coeffRaw_foldr (e0 c0 : Rat) (q : List (Rat × Rat)) (e : Rat) :
    c0 * coeffRaw q (e - e0) =
      q.foldr (fun s acc => (if e0 + s.1 == e then c0 * s.2 else 0) + acc) 0 := by
  induction q with
  | nil =>
    change c0 * 0 = 0
    exact Rat.mul_zero c0
  | cons s ss ih =>
    rcases s with ⟨e2, c2⟩
    simp only [coeffRaw, List.foldr_cons]
    have heq : (e2 == e - e0) = (e0 + e2 == e) := by
      cases h1 : (e2 == e - e0) <;> cases h2 : (e0 + e2 == e)
      · rfl
      · have h2' : e0 + e2 = e := by simpa using h2
        have h1' : e2 = e - e0 := by
          have := congrArg (· - e0) h2'
          rwa [Rat.add_comm e0 e2, Rat.add_sub_cancel] at this
        have : (e2 == e - e0) = true := by simp [h1']
        rw [this] at h1; contradiction
      · have h1' : e2 = e - e0 := by simpa using h1
        have h2' : e0 + e2 = e := by rw [h1', Rat.add_comm e0, Rat.sub_add_cancel]
        have : (e0 + e2 == e) = true := by simp [h2']
        rw [this] at h2; contradiction
      · rfl
    rw [heq]
    if h : (e0 + e2 == e) = true then
      rw [if_pos h, if_pos h, Rat.mul_add, ih]
    else
      rw [if_neg h, if_neg h, Rat.zero_add, ih]

theorem coeffRaw_mulRaw_comm (p q : List (Rat × Rat)) (e : Rat) :
    coeffRaw (mulRaw p q) e = coeffRaw (mulRaw q p) e := by
  rw [coeffRaw_mulRaw, coeffRaw_mulRaw]
  have hp : p.foldr (fun t acc => t.2 * coeffRaw q (e - t.1) + acc) 0 =
      p.foldr (fun t acc => q.foldr (fun s acc2 => (if t.1 + s.1 == e then t.2 * s.2 else 0) + acc2) 0 + acc) 0 := by
    congr 1
    funext t acc
    rw [mul_coeffRaw_foldr]
  have hq : q.foldr (fun s acc => s.2 * coeffRaw p (e - s.1) + acc) 0 =
      q.foldr (fun s acc => p.foldr (fun t acc2 => (if t.1 + s.1 == e then t.2 * s.2 else 0) + acc2) 0 + acc) 0 := by
    congr 1
    funext s acc
    rw [mul_coeffRaw_foldr]
    congr 1
    clear hp; induction p with
    | nil => rfl
    | cons t ts ihp =>
      simp only [List.foldr_cons]
      rw [ihp, Rat.add_comm s.1 t.1]
      split
      · rw [Rat.mul_comm s.2 t.2]
      · rfl
  rw [hp, hq, foldr_swap]


theorem coeffRaw_mulRaw_assoc (p q r : List (Rat × Rat)) (e : Rat) :
    coeffRaw (mulRaw (mulRaw p q) r) e = coeffRaw (mulRaw p (mulRaw q r)) e := by
  rw [coeffRaw_mulRaw_comm (mulRaw p q) r e]
  rw [coeffRaw_mulRaw r (mulRaw p q) e, coeffRaw_mulRaw p (mulRaw q r) e]
  have hr1 : r.foldr (fun t acc => t.2 * coeffRaw (mulRaw p q) (e - t.1) + acc) 0 =
      r.foldr (fun t acc => p.foldr (fun s acc2 => t.2 * (s.2 * coeffRaw q (e - t.1 - s.1)) + acc2) 0 + acc) 0 := by
    congr 1
    funext t acc
    rw [coeffRaw_mulRaw, foldr_mul_left]
  have hp1 : p.foldr (fun s acc => s.2 * coeffRaw (mulRaw q r) (e - s.1) + acc) 0 =
      p.foldr (fun s acc => r.foldr (fun t acc2 => t.2 * (s.2 * coeffRaw q (e - t.1 - s.1)) + acc2) 0 + acc) 0 := by
    congr 1
    funext s acc
    rw [coeffRaw_mulRaw_comm q r (e - s.1), coeffRaw_mulRaw r q (e - s.1), foldr_mul_left]
    congr 1
    clear hr1
    induction r with
    | nil => rfl
    | cons t ts iht =>
      simp only [List.foldr_cons]
      rw [iht]
      have hsub : e - s.1 - t.1 = e - t.1 - s.1 := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.add_assoc, Rat.add_comm (-s.1) (-t.1), ← Rat.add_assoc]
      rw [hsub, ← Rat.mul_assoc, Rat.mul_comm s.2 t.2, Rat.mul_assoc]
  rw [hr1, hp1, foldr_swap]

theorem coeffRaw_one (e : Rat) : coeffRaw [(0, 1)] e = if e == 0 then 1 else 0 := by
  simp only [coeffRaw]
  have heq : ((0 : Rat) == e) = (e == 0) := by
    cases h1 : ((0 : Rat) == e) <;> cases h2 : (e == 0)
    · rfl
    · have h2' : e = 0 := by simpa using h2
      subst h2'; simp at h1
    · have h1' : (0 : Rat) = e := by simpa using h1
      subst h1'; simp at h2
    · rfl
  rw [heq]
  split <;> simp [Rat.add_zero]

theorem coeffRaw_one_mul (p : List (Rat × Rat)) (e : Rat) :
    coeffRaw (mulRaw [(0, 1)] p) e = coeffRaw p e := by
  rw [coeffRaw_mulRaw]
  simp only [List.foldr_cons, List.foldr_nil, Rat.one_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem coeffRaw_left_distrib (p q r : List (Rat × Rat)) (e : Rat) :
    coeffRaw (mulRaw p (mergeAdd q r)) e =
      coeffRaw (mulRaw p q) e + coeffRaw (mulRaw p r) e := by
  rw [coeffRaw_mulRaw, coeffRaw_mulRaw, coeffRaw_mulRaw, ← foldr_add_linear]
  congr 1
  funext t acc
  rw [coeffRaw_mergeAdd, Rat.mul_add]

def valRaw : List (Rat × Rat) → Option Rat
  | [] => none
  | (e, _) :: _ => some e

theorem leVal_valRaw_of_coeff_ne_zero {p : List (Rat × Rat)} (hp : IsCanonPoly p)
    {e : Rat} (hc : coeffRaw p e ≠ 0) :
    leVal (valRaw p) (some e) := by
  cases p with
  | nil => exact absurd rfl hc
  | cons x xs =>
    rcases x with ⟨e0, c0⟩
    change e0 ≤ e
    if h : e < e0 then
      exact absurd (coeffRaw_eq_zero_of_tail (canon_tail hp) (canon_head_tail hp) (Rat.le_of_lt h))
        (by
          -- wait: coeffRaw ((e0, c0) :: xs) e = 0 if e < e0
          intro _
          unfold coeffRaw at hc
          have hne : ¬ (e0 == e) = true := by
            intro hbeq
            have heq : e0 = e := by simpa using hbeq
            rw [heq] at h
            exact Rat.lt_irrefl h
          rw [if_neg hne] at hc
          exact hc (coeffRaw_eq_zero_of_tail (canon_tail hp) (canon_head_tail hp) (Rat.le_of_lt h)))
    else
      exact Rat.not_lt.mp h

theorem coeffRaw_mulRaw_lt {e0 c0 : Rat} {p' q : List (Rat × Rat)}
    (hp : IsCanonPoly ((e0, c0) :: p')) (hq : IsCanonPoly q)
    {e1 : Rat} {q' : List (Rat × Rat)} {c1 : Rat} (hqeq : q = (e1, c1) :: q')
    {e : Rat} (he : e < e0 + e1) :
    coeffRaw (mulRaw ((e0, c0) :: p') q) e = 0 := by
  rw [coeffRaw_mulRaw]
  have hfold : ∀ (l : List (Rat × Rat)), IsCanonPoly l →
      (∀ t ∈ l, e0 ≤ t.1) →
      l.foldr (fun t acc => t.2 * coeffRaw q (e - t.1) + acc) 0 = 0 := by
    intro l hl hge
    induction l with
    | nil => rfl
    | cons t ts iht =>
      simp only [List.foldr_cons]
      have ht := hge t (List.Mem.head ts)
      have hsub : e - t.1 < e1 := by
        have h1 : e < t.1 + e1 := rat_lt_of_lt_of_le he (Rat.add_le_add_right.mpr ht)
        have h2 : e + -t.1 < t.1 + e1 + -t.1 := Rat.add_lt_add_right.mpr h1
        rw [← Rat.sub_eq_add_neg, Rat.add_comm t.1 e1, ← Rat.sub_eq_add_neg, Rat.add_sub_cancel] at h2
        exact h2
      have hcq : coeffRaw q (e - t.1) = 0 := by
        rw [hqeq]
        unfold coeffRaw
        have hne : ¬ (e1 == e - t.1) = true := by
          intro hbeq
          have heq : e1 = e - t.1 := by simpa using hbeq
          rw [heq] at hsub
          exact Rat.lt_irrefl hsub
        rw [if_neg hne]
        rw [hqeq] at hq
        exact coeffRaw_eq_zero_of_tail (canon_tail hq) (canon_head_tail hq) (Rat.le_of_lt hsub)
      rw [hcq, Rat.mul_zero, Rat.zero_add]
      exact iht (canon_tail hl) (fun s hs => hge s (List.Mem.tail t hs))
  apply hfold _ hp
  intro t ht
  cases ht with
  | head => exact Rat.le_refl
  | tail _ hm =>
    have htail : IsCanonTail e0 p' := canon_head_tail hp
    have hlt : e0 < t.1 := by
      have hp' := canon_tail hp
      clear hfold hp hq
      revert hp' htail
      induction p' with
      | nil => intro _ _; cases hm
      | cons y ys ihy =>
        intro htail hp'
        cases hm with
        | head => exact htail
        | tail _ hm2 => exact ihy hm2 (canon_tail_mono htail (canon_head_tail hp')) (canon_tail hp')
    exact Rat.le_of_lt hlt

theorem coeffRaw_mulRaw_head {e0 c0 : Rat} {p' : List (Rat × Rat)}
    {e1 c1 : Rat} {q' : List (Rat × Rat)}
    (hp : IsCanonPoly ((e0, c0) :: p')) (hq : IsCanonPoly ((e1, c1) :: q')) :
    coeffRaw (mulRaw ((e0, c0) :: p') ((e1, c1) :: q')) (e0 + e1) = c0 * c1 := by
  rw [coeffRaw_mulRaw]
  simp only [List.foldr_cons]
  have h1 : coeffRaw ((e1, c1) :: q') (e0 + e1 - e0) = c1 := by
    rw [Rat.add_comm e0 e1, Rat.add_sub_cancel, coeffRaw_head hq]
  have hrest : p'.foldr (fun t acc => t.2 * coeffRaw ((e1, c1) :: q') (e0 + e1 - t.1) + acc) 0 = 0 := by
    have htail : IsCanonTail e0 p' := canon_head_tail hp
    have hp' : IsCanonPoly p' := canon_tail hp
    clear hp
    induction p' with
    | nil => rfl
    | cons t ts iht =>
      simp only [List.foldr_cons]
      have hlt : e0 < t.1 := htail
      have hsub : e0 + e1 - t.1 < e1 := by
        have h2 : e0 + e1 < t.1 + e1 := Rat.add_lt_add_right.mpr hlt
        have h3 : e0 + e1 + -t.1 < t.1 + e1 + -t.1 := Rat.add_lt_add_right.mpr h2
        rw [← Rat.sub_eq_add_neg, Rat.add_comm t.1 e1, ← Rat.sub_eq_add_neg, Rat.add_sub_cancel] at h3
        exact h3
      have hcq : coeffRaw ((e1, c1) :: q') (e0 + e1 - t.1) = 0 := by
        unfold coeffRaw
        have hne : ¬ (e1 == e0 + e1 - t.1) = true := by
          intro hbeq
          have heq : e1 = e0 + e1 - t.1 := by simpa using hbeq
          rw [← heq] at hsub
          exact Rat.lt_irrefl hsub
        rw [if_neg hne]
        exact coeffRaw_eq_zero_of_tail (canon_tail hq) (canon_head_tail hq) (Rat.le_of_lt hsub)
      rw [hcq, Rat.mul_zero, Rat.zero_add]
      exact iht (canon_tail_mono hlt (canon_head_tail hp')) (canon_tail hp')
  rw [h1, hrest, Rat.add_zero]

theorem valRaw_mulRaw {p q : List (Rat × Rat)} (hp : IsCanonPoly p) (hq : IsCanonPoly q) :
    valRaw (mulRaw p q) = addVal (valRaw p) (valRaw q) := by
  cases p with
  | nil => rfl
  | cons x xs =>
    rcases x with ⟨e0, c0⟩
    cases q with
    | nil =>
      have h0 : mulRaw ((e0, c0) :: xs) [] = [] := by
        have htriv : IsCanonPoly [] := trivial
        apply canon_ext (mulRaw_canon _ [] htriv) htriv
        intro e
        rw [coeffRaw_mulRaw_comm, coeffRaw_mulRaw]
        rfl
      rw [h0]
      rfl
    | cons y ys =>
      rcases y with ⟨e1, c1⟩
      have hprod_ne : c0 * c1 ≠ 0 := by
        intro hmul
        have h1 := congrArg (c0⁻¹ * ·) hmul
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (canon_head_ne hp), Rat.one_mul, Rat.mul_zero] at h1
        exact canon_head_ne hq h1
      have hcoeff := coeffRaw_mulRaw_head hp hq
      have hcan := mulRaw_canon ((e0, c0) :: xs) ((e1, c1) :: ys) hq
      cases hm : mulRaw ((e0, c0) :: xs) ((e1, c1) :: ys) with
      | nil =>
        rw [hm] at hcoeff
        exact absurd hcoeff.symm hprod_ne
      | cons z zs =>
        rcases z with ⟨ez, cz⟩
        rw [hm] at hcan
        have hle1 : ez ≤ e0 + e1 := by
          have := leVal_valRaw_of_coeff_ne_zero hcan (by rw [← hm, hcoeff]; exact hprod_ne)
          exact this
        have hle2 : e0 + e1 ≤ ez := by
          by_contra hlt
          have hlt' := Rat.not_le.mp hlt
          have hz0 := coeffRaw_mulRaw_lt hp hq rfl hlt'
          rw [hm, coeffRaw_head hcan] at hz0
          exact canon_head_ne hcan hz0
        have heq : ez = e0 + e1 := Rat.le_antisymm hle1 hle2
        change some ez = some (e0 + e1)
        rw [heq]

theorem valRaw_mergeAdd_ge {p q : List (Rat × Rat)} (hp : IsCanonPoly p) (hq : IsCanonPoly q) :
    leVal (minVal (valRaw p) (valRaw q)) (valRaw (mergeAdd p q)) := by
  have hcan := mergeAdd_canon p q hp hq
  cases hm : mergeAdd p q with
  | nil => trivial
  | cons z zs =>
    rcases z with ⟨ez, cz⟩
    rw [hm] at hcan
    have hcz : coeffRaw (mergeAdd p q) ez ≠ 0 := by
      rw [hm, coeffRaw_head hcan]
      exact canon_head_ne hcan
    rw [coeffRaw_mergeAdd] at hcz
    if hp0 : coeffRaw p ez = 0 then
      have hq0 : coeffRaw q ez ≠ 0 := by
        intro hqz
        rw [hp0, hqz, Rat.add_zero] at hcz
        exact hcz rfl
      exact leVal_trans (leVal_minVal_right _ _) (leVal_valRaw_of_coeff_ne_zero hq hq0)
    else
      exact leVal_trans (leVal_minVal_left _ _) (leVal_valRaw_of_coeff_ne_zero hp hp0)

end LaurentPoly

section FracField

abbrev LPoly := { l : List (Rat × Rat) // IsCanonPoly l }

def lzero : LPoly := ⟨[], trivial⟩
def lone : LPoly := ⟨[(0, 1)], by change (1 : Rat) ≠ 0; decide⟩

def ladd (p q : LPoly) : LPoly := ⟨mergeAdd p.1 q.1, mergeAdd_canon p.1 q.1 p.2 q.2⟩
def lneg (p : LPoly) : LPoly := ⟨negRaw p.1, (negRaw_canon_aux p.1 p.2).1⟩
def lmul (p q : LPoly) : LPoly := ⟨mulRaw p.1 q.1, mulRaw_canon p.1 q.1 q.2⟩

theorem lpoly_ext {p q : LPoly} (h : ∀ e, coeffRaw p.1 e = coeffRaw q.1 e) : p = q :=
  Subtype.ext (canon_ext p.2 q.2 h)

theorem ladd_assoc (a b c : LPoly) : ladd (ladd a b) c = ladd a (ladd b c) := by
  apply lpoly_ext; intro e
  change coeffRaw (mergeAdd (mergeAdd a.1 b.1) c.1) e = coeffRaw (mergeAdd a.1 (mergeAdd b.1 c.1)) e
  rw [coeffRaw_mergeAdd, coeffRaw_mergeAdd, coeffRaw_mergeAdd, coeffRaw_mergeAdd, Rat.add_assoc]

theorem ladd_comm (a b : LPoly) : ladd a b = ladd b a := by
  apply lpoly_ext; intro e
  change coeffRaw (mergeAdd a.1 b.1) e = coeffRaw (mergeAdd b.1 a.1) e
  rw [coeffRaw_mergeAdd, coeffRaw_mergeAdd, Rat.add_comm]

theorem lzero_add (a : LPoly) : ladd lzero a = a := by
  apply lpoly_ext; intro e
  change coeffRaw (mergeAdd [] a.1) e = coeffRaw a.1 e
  rw [coeffRaw_mergeAdd]
  change 0 + coeffRaw a.1 e = coeffRaw a.1 e
  rw [Rat.zero_add]

theorem ladd_zero (a : LPoly) : ladd a lzero = a := by
  rw [ladd_comm, lzero_add]

theorem ladd_left_neg (a : LPoly) : ladd (lneg a) a = lzero := by
  apply lpoly_ext; intro e
  change coeffRaw (mergeAdd (negRaw a.1) a.1) e = 0
  rw [coeffRaw_mergeAdd, coeffRaw_negRaw, Rat.neg_add_cancel]

theorem lmul_assoc (a b c : LPoly) : lmul (lmul a b) c = lmul a (lmul b c) := by
  apply lpoly_ext; intro e
  exact coeffRaw_mulRaw_assoc a.1 b.1 c.1 e

theorem lmul_comm (a b : LPoly) : lmul a b = lmul b a := by
  apply lpoly_ext; intro e
  exact coeffRaw_mulRaw_comm a.1 b.1 e

theorem lmul_left_comm (a b c : LPoly) : lmul a (lmul b c) = lmul b (lmul a c) := by
  rw [← lmul_assoc, lmul_comm a b, lmul_assoc]

theorem lone_mul (a : LPoly) : lmul lone a = a := by
  apply lpoly_ext; intro e
  exact coeffRaw_one_mul a.1 e

theorem lleft_distrib (a b c : LPoly) : lmul a (ladd b c) = ladd (lmul a b) (lmul a c) := by
  apply lpoly_ext; intro e
  change coeffRaw (mulRaw a.1 (mergeAdd b.1 c.1)) e = coeffRaw (mergeAdd (mulRaw a.1 b.1) (mulRaw a.1 c.1)) e
  rw [coeffRaw_left_distrib, coeffRaw_mergeAdd]

theorem lzero_ne_lone : lzero ≠ lone := by
  intro h
  have := congrArg Subtype.val h
  contradiction

theorem valRaw_eq_none_iff (p : LPoly) : valRaw p.1 = none ↔ p = lzero := by
  cases hp : p.1 with
  | nil =>
    constructor
    · intro _; exact Subtype.ext hp
    · intro _; rfl
  | cons x xs =>
    constructor
    · intro h; change some x.1 = none at h; contradiction
    · intro h; have := congrArg Subtype.val h; rw [hp] at this; contradiction

theorem lmul_ne_zero {a b : LPoly} (ha : a ≠ lzero) (hb : b ≠ lzero) : lmul a b ≠ lzero := by
  intro h
  have hv : valRaw (lmul a b).1 = none := (valRaw_eq_none_iff _).mpr h
  change valRaw (mulRaw a.1 b.1) = none at hv
  rw [valRaw_mulRaw a.2 b.2] at hv
  cases hva : valRaw a.1 with
  | none => exact ha ((valRaw_eq_none_iff a).mp hva)
  | some qa =>
    cases hvb : valRaw b.1 with
    | none => exact hb ((valRaw_eq_none_iff b).mp hvb)
    | some qb =>
      rw [hva, hvb] at hv
      contradiction

theorem lmul_cancel_left {c a b : LPoly} (hc : c ≠ lzero) (h : lmul c a = lmul c b) : a = b := by
  have hdiff : lmul c (ladd a (lneg b)) = lzero := by
    rw [lleft_distrib, h]
    apply lpoly_ext; intro e
    change coeffRaw (mergeAdd (mulRaw c.1 b.1) (mulRaw c.1 (negRaw b.1))) e = 0
    rw [coeffRaw_mergeAdd, coeffRaw_mulRaw, coeffRaw_mulRaw, ← foldr_add_linear]
    have h0 : ∀ l : List (Rat × Rat),
        l.foldr (fun t acc => t.2 * coeffRaw b.1 (e - t.1) + t.2 * coeffRaw (negRaw b.1) (e - t.1) + acc) 0 = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.foldr_cons]
        rw [coeffRaw_negRaw, ← Rat.mul_add, Rat.add_neg_cancel, Rat.mul_zero, Rat.zero_add]
        exact ih
    exact h0 c.1
  have hab0 : ladd a (lneg b) = lzero := by
    if hab : ladd a (lneg b) = lzero then exact hab
    else exact absurd hdiff (lmul_ne_zero hc hab)
  have h1 := congrArg (ladd · b) hab0
  rw [ladd_assoc, ladd_left_neg, ladd_zero, lzero_add] at h1
  exact h1

theorem lright_distrib (a b c : LPoly) : lmul (ladd a b) c = ladd (lmul a c) (lmul b c) := by
  rw [lmul_comm, lleft_distrib, lmul_comm c a, lmul_comm c b]

theorem lzero_mul (a : LPoly) : lmul lzero a = lzero := by
  apply lpoly_ext; intro e; rfl

theorem lmul_zero (a : LPoly) : lmul a lzero = lzero := by
  rw [lmul_comm, lzero_mul]

theorem lmul_one (a : LPoly) : lmul a lone = a := by
  rw [lmul_comm, lone_mul]

theorem lneg_add_cancel (a : LPoly) : ladd a (lneg a) = lzero := by
  rw [ladd_comm, ladd_left_neg]

theorem lmul_neg (a b : LPoly) : lmul a (lneg b) = lneg (lmul a b) := by
  have h : ladd (lmul a b) (lmul a (lneg b)) = lzero := by
    rw [← lleft_distrib, lneg_add_cancel, lmul_zero]
  have h1 := congrArg (ladd (lneg (lmul a b)) ·) h
  rw [← ladd_assoc, ladd_left_neg, lzero_add, ladd_zero] at h1
  exact h1

theorem lneg_mul (a b : LPoly) : lmul (lneg a) b = lneg (lmul a b) := by
  rw [lmul_comm, lmul_neg, lmul_comm]

abbrev Pair := LPoly × { q : LPoly // q ≠ lzero }

def pairRel (x y : Pair) : Prop :=
  lmul x.1 y.2.1 = lmul y.1 x.2.1

theorem lmul_4_1324 (a b c d : LPoly) :
    lmul (lmul a b) (lmul c d) = lmul (lmul a c) (lmul b d) := by
  rw [lmul_assoc, lmul_left_comm b c d, ← lmul_assoc]

instance pairSetoid : Setoid Pair where
  r := pairRel
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {x y z} hxy hyz => by
      apply lmul_cancel_left y.2.2
      have hxy' : lmul x.1 y.2.1 = lmul y.1 x.2.1 := hxy
      have hyz' : lmul y.1 z.2.1 = lmul z.1 y.2.1 := hyz
      have h1 : lmul y.2.1 (lmul x.1 z.2.1) = lmul (lmul x.1 y.2.1) z.2.1 := by
        rw [lmul_left_comm y.2.1 x.1 z.2.1, ← lmul_assoc]
      have h2 : lmul (lmul y.1 x.2.1) z.2.1 = lmul (lmul y.1 z.2.1) x.2.1 := by
        rw [lmul_assoc, lmul_comm x.2.1 z.2.1, ← lmul_assoc]
      have h3 : lmul (lmul z.1 y.2.1) x.2.1 = lmul y.2.1 (lmul z.1 x.2.1) := by
        rw [lmul_assoc, lmul_comm y.2.1 x.2.1, ← lmul_assoc, lmul_comm (lmul z.1 x.2.1) y.2.1]
      rw [h1, hxy', h2, hyz', h3]
  }

abbrev Frac := Quotient pairSetoid

def fmk (p : LPoly) (q : LPoly) (hq : q ≠ lzero) : Frac :=
  Quotient.mk pairSetoid (p, ⟨q, hq⟩)

def fzero : Frac := fmk lzero lone lzero_ne_lone.symm
def fone : Frac := fmk lone lone lzero_ne_lone.symm

def fadd : Frac → Frac → Frac :=
  Quotient.lift₂
    (fun x y => fmk (ladd (lmul x.1 y.2.1) (lmul y.1 x.2.1)) (lmul x.2.1 y.2.1) (lmul_ne_zero x.2.2 y.2.2))
    (fun x1 y1 x2 y2 hx hy => by
      apply Quotient.sound
      change lmul (ladd (lmul x1.1 y1.2.1) (lmul y1.1 x1.2.1)) (lmul x2.2.1 y2.2.1) =
        lmul (ladd (lmul x2.1 y2.2.1) (lmul y2.1 x2.2.1)) (lmul x1.2.1 y1.2.1)
      have hx' : lmul x1.1 x2.2.1 = lmul x2.1 x1.2.1 := hx
      have hy' : lmul y1.1 y2.2.1 = lmul y2.1 y1.2.1 := hy
      rw [lright_distrib, lright_distrib]
      congr 1
      · rw [lmul_4_1324 x1.1 y1.2.1 x2.2.1 y2.2.1, hx',
            lmul_4_1324 x2.1 y2.2.1 x1.2.1 y1.2.1, lmul_comm y1.2.1 y2.2.1]
      · rw [lmul_comm x2.2.1 y2.2.1, lmul_4_1324 y1.1 x1.2.1 y2.2.1 x2.2.1, hy',
            lmul_comm x1.2.1 y1.2.1, lmul_4_1324 y2.1 x2.2.1 y1.2.1 x1.2.1, lmul_comm x1.2.1 x2.2.1])

def fneg : Frac → Frac :=
  Quotient.lift
    (fun x => fmk (lneg x.1) x.2.1 x.2.2)
    (fun x y h => by
      apply Quotient.sound
      change lmul (lneg x.1) y.2.1 = lmul (lneg y.1) x.2.1
      have h' : lmul x.1 y.2.1 = lmul y.1 x.2.1 := h
      rw [lneg_mul, lneg_mul, h'])

def fmul : Frac → Frac → Frac :=
  Quotient.lift₂
    (fun x y => fmk (lmul x.1 y.1) (lmul x.2.1 y.2.1) (lmul_ne_zero x.2.2 y.2.2))
    (fun x1 y1 x2 y2 hx hy => by
      apply Quotient.sound
      change lmul (lmul x1.1 y1.1) (lmul x2.2.1 y2.2.1) = lmul (lmul x2.1 y2.1) (lmul x1.2.1 y1.2.1)
      have hx' : lmul x1.1 x2.2.1 = lmul x2.1 x1.2.1 := hx
      have hy' : lmul y1.1 y2.2.1 = lmul y2.1 y1.2.1 := hy
      rw [lmul_4_1324, hx', hy', lmul_4_1324])

def finv : Frac → Frac :=
  Quotient.lift
    (fun x => if h : x.1 = lzero then fzero else fmk x.2.1 x.1 h)
    (fun x y h => by
      have h' : lmul x.1 y.2.1 = lmul y.1 x.2.1 := h
      if hx : x.1 = lzero then
        have hy : y.1 = lzero := by
          rw [hx, lzero_mul] at h'
          if hy0 : y.1 = lzero then exact hy0
          else exact absurd h'.symm (lmul_ne_zero hy0 x.2.2)
        rw [dif_pos hx, dif_pos hy]
      else
        have hy : y.1 ≠ lzero := by
          intro hy0
          rw [hy0, lzero_mul] at h'
          exact lmul_ne_zero hx y.2.2 h'
        rw [dif_neg hx, dif_neg hy]
        apply Quotient.sound
        change lmul x.2.1 y.1 = lmul y.2.1 x.1
        rw [lmul_comm x.2.1 y.1, lmul_comm y.2.1 x.1, h'])

def subOptRat : Option Rat → Option Rat → Option Rat
  | some a, some b => some (a - b)
  | _, _ => none

def fv : Frac → Option Rat :=
  Quotient.lift
    (fun x => subOptRat (valRaw x.1.1) (valRaw x.2.1.1))
    (fun x y h => by
      have h' : lmul x.1 y.2.1 = lmul y.1 x.2.1 := h
      have hv := congrArg (fun z : LPoly => valRaw z.1) h'
      change valRaw (mulRaw x.1.1 y.2.1.1) = valRaw (mulRaw y.1.1 x.2.1.1) at hv
      rw [valRaw_mulRaw x.1.2 y.2.1.2, valRaw_mulRaw y.1.2 x.2.1.2] at hv
      cases hxq : valRaw x.2.1.1 with
      | none => exact absurd ((valRaw_eq_none_iff _).mp hxq) x.2.2
      | some qx =>
        cases hyq : valRaw y.2.1.1 with
        | none => exact absurd ((valRaw_eq_none_iff _).mp hyq) y.2.2
        | some qy =>
          cases hxp : valRaw x.1.1 with
          | none =>
            rw [hxp, hxq, hyq] at hv
            cases hyp : valRaw y.1.1 with
            | none => rfl
            | some py => rw [hyp] at hv; contradiction
          | some px =>
            cases hyp : valRaw y.1.1 with
            | none => rw [hxp, hyp, hyq] at hv; contradiction
            | some py =>
              rw [hxp, hxq, hyp, hyq] at hv
              change some (px + qy) = some (py + qx) at hv
              injection hv with heq
              change some (px - qx) = some (py - qy)
              congr 1
              have h1 : (px + qy) - qy - qx = (py + qx) - qx - qy := by
                rw [heq, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
                    Rat.add_assoc, Rat.add_comm (-qy) (-qx), ← Rat.add_assoc]
              rw [Rat.add_sub_cancel, Rat.add_sub_cancel] at h1
              exact h1)

theorem fadd_assoc (a b c : Frac) : fadd (fadd a b) c = fadd a (fadd b c) := by
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  induction c using Quotient.inductionOn with | _ z =>
  apply Quotient.sound
  change lmul (ladd (lmul (ladd (lmul x.1 y.2.1) (lmul y.1 x.2.1)) z.2.1)
                    (lmul z.1 (lmul x.2.1 y.2.1)))
              (lmul x.2.1 (lmul y.2.1 z.2.1)) =
         lmul (ladd (lmul x.1 (lmul y.2.1 z.2.1))
                    (lmul (ladd (lmul y.1 z.2.1) (lmul z.1 y.2.1)) x.2.1))
              (lmul (lmul x.2.1 y.2.1) z.2.1)
  rw [lmul_assoc x.2.1 y.2.1 z.2.1]
  congr 1
  rw [lright_distrib, lright_distrib, ladd_assoc]
  congr 1
  · rw [lmul_assoc]
  · congr 1
    · rw [lmul_assoc, lmul_comm x.2.1 z.2.1, ← lmul_assoc]
    · rw [lmul_comm x.2.1 y.2.1, ← lmul_assoc]

theorem fadd_comm (a b : Frac) : fadd a b = fadd b a := by
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  apply Quotient.sound
  change lmul (ladd (lmul x.1 y.2.1) (lmul y.1 x.2.1)) (lmul y.2.1 x.2.1) =
         lmul (ladd (lmul y.1 x.2.1) (lmul x.1 y.2.1)) (lmul x.2.1 y.2.1)
  rw [ladd_comm (lmul x.1 y.2.1), lmul_comm y.2.1 x.2.1]

theorem fzero_add (a : Frac) : fadd fzero a = a := by
  induction a using Quotient.inductionOn with | _ x =>
  apply Quotient.sound
  change lmul (ladd (lmul lzero x.2.1) (lmul x.1 lone)) x.2.1 = lmul x.1 (lmul lone x.2.1)
  rw [lzero_mul, lzero_add, lmul_one, lone_mul]

theorem fadd_left_neg (a : Frac) : fadd (fneg a) a = fzero := by
  induction a using Quotient.inductionOn with | _ x =>
  apply Quotient.sound
  change lmul (ladd (lmul (lneg x.1) x.2.1) (lmul x.1 x.2.1)) lone = lmul lzero (lmul x.2.1 x.2.1)
  rw [← lright_distrib, ladd_left_neg, lzero_mul, lzero_mul, lzero_mul]

theorem fmul_assoc (a b c : Frac) : fmul (fmul a b) c = fmul a (fmul b c) := by
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  induction c using Quotient.inductionOn with | _ z =>
  apply Quotient.sound
  change lmul (lmul (lmul x.1 y.1) z.1) (lmul x.2.1 (lmul y.2.1 z.2.1)) =
         lmul (lmul x.1 (lmul y.1 z.1)) (lmul (lmul x.2.1 y.2.1) z.2.1)
  rw [lmul_assoc x.1 y.1 z.1, lmul_assoc x.2.1 y.2.1 z.2.1]

theorem fmul_comm (a b : Frac) : fmul a b = fmul b a := by
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  apply Quotient.sound
  change lmul (lmul x.1 y.1) (lmul y.2.1 x.2.1) = lmul (lmul y.1 x.1) (lmul x.2.1 y.2.1)
  rw [lmul_comm x.1 y.1, lmul_comm y.2.1 x.2.1]

theorem fone_mul (a : Frac) : fmul fone a = a := by
  induction a using Quotient.inductionOn with | _ x =>
  apply Quotient.sound
  change lmul (lmul lone x.1) x.2.1 = lmul x.1 (lmul lone x.2.1)
  rw [lone_mul, lone_mul]

theorem fleft_distrib (a b c : Frac) : fmul a (fadd b c) = fadd (fmul a b) (fmul a c) := by
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  induction c using Quotient.inductionOn with | _ z =>
  apply Quotient.sound
  change lmul (lmul x.1 (ladd (lmul y.1 z.2.1) (lmul z.1 y.2.1)))
              (lmul (lmul x.2.1 y.2.1) (lmul x.2.1 z.2.1)) =
         lmul (ladd (lmul (lmul x.1 y.1) (lmul x.2.1 z.2.1))
                    (lmul (lmul x.1 z.1) (lmul x.2.1 y.2.1)))
              (lmul x.2.1 (lmul y.2.1 z.2.1))
  rw [lleft_distrib, lright_distrib, lright_distrib]
  congr 1
  · simp only [lmul_assoc]
    congr 1; congr 1
    rw [lmul_left_comm z.2.1 x.2.1]
    congr 1; congr 1
    rw [lmul_left_comm y.2.1 x.2.1]
  · simp only [lmul_assoc]
    congr 1
    rw [lmul_left_comm y.2.1 x.2.1]
    congr 1; congr 1
    rw [lmul_left_comm y.2.1 x.2.1]

theorem fmul_inv_cancel (a : Frac) (ha : a ≠ fzero) : fmul a (finv a) = fone := by
  induction a using Quotient.inductionOn with | _ x =>
  have hx : x.1 ≠ lzero := by
    intro hx0
    apply ha
    apply Quotient.sound
    change lmul x.1 lone = lmul lzero x.2.1
    rw [hx0, lzero_mul, lzero_mul]
  change fmul (Quotient.mk pairSetoid x) (if h : x.1 = lzero then fzero else fmk x.2.1 x.1 h) = fone
  rw [dif_neg hx]
  apply Quotient.sound
  change lmul (lmul x.1 x.2.1) lone = lmul lone (lmul x.2.1 x.1)
  rw [lmul_one, lone_mul, lmul_comm]

theorem fzero_ne_fone : fzero ≠ fone := by
  intro h
  have h' := Quotient.exact h
  change lmul lzero lone = lmul lone lone at h'
  rw [lzero_mul, lone_mul] at h'
  exact lzero_ne_lone h'

theorem fv_zero : fv fzero = none := rfl

theorem fv_mul (a b : Frac) : fv (fmul a b) = addVal (fv a) (fv b) := by
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  change subOptRat (valRaw (mulRaw x.1.1 y.1.1)) (valRaw (mulRaw x.2.1.1 y.2.1.1)) =
         addVal (subOptRat (valRaw x.1.1) (valRaw x.2.1.1)) (subOptRat (valRaw y.1.1) (valRaw y.2.1.1))
  rw [valRaw_mulRaw x.1.2 y.1.2, valRaw_mulRaw x.2.1.2 y.2.1.2]
  cases hxq : valRaw x.2.1.1 with
  | none => exact absurd ((valRaw_eq_none_iff _).mp hxq) x.2.2
  | some qx =>
    cases hyq : valRaw y.2.1.1 with
    | none => exact absurd ((valRaw_eq_none_iff _).mp hyq) y.2.2
    | some qy =>
      cases hxp : valRaw x.1.1 with
      | none => rfl
      | some px =>
        cases hyp : valRaw y.1.1 with
        | none => rfl
        | some py =>
          change some ((px + py) - (qx + qy)) = some ((px - qx) + (py - qy))
          congr 1
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
              Rat.add_assoc, ← Rat.add_assoc py (-qx) (-qy), Rat.add_comm py (-qx),
              Rat.add_assoc (-qx) py (-qy), ← Rat.add_assoc px (-qx)]

theorem fv_add_ge (a b : Frac) : leVal (minVal (fv a) (fv b)) (fv (fadd a b)) := by
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  change leVal (minVal (subOptRat (valRaw x.1.1) (valRaw x.2.1.1)) (subOptRat (valRaw y.1.1) (valRaw y.2.1.1)))
               (subOptRat (valRaw (mergeAdd (mulRaw x.1.1 y.2.1.1) (mulRaw y.1.1 x.2.1.1)))
                          (valRaw (mulRaw x.2.1.1 y.2.1.1)))
  have hm := valRaw_mergeAdd_ge (mulRaw_canon x.1.1 y.2.1.1 y.2.1.2) (mulRaw_canon y.1.1 x.2.1.1 x.2.1.2)
  rw [valRaw_mulRaw x.1.2 y.2.1.2, valRaw_mulRaw y.1.2 x.2.1.2] at hm
  rw [valRaw_mulRaw x.2.1.2 y.2.1.2]
  cases hxq : valRaw x.2.1.1 with
  | none => exact absurd ((valRaw_eq_none_iff _).mp hxq) x.2.2
  | some qx =>
    cases hyq : valRaw y.2.1.1 with
    | none => exact absurd ((valRaw_eq_none_iff _).mp hyq) y.2.2
    | some qy =>
      rw [hxq, hyq] at hm
      cases hm_val : valRaw (mergeAdd (mulRaw x.1.1 y.2.1.1) (mulRaw y.1.1 x.2.1.1)) with
      | none => trivial
      | some m =>
        rw [hm_val] at hm
        cases hxp : valRaw x.1.1 with
        | none =>
          rw [hxp] at hm
          cases hyp : valRaw y.1.1 with
          | none => rw [hyp] at hm; exact hm
          | some py =>
            rw [hyp] at hm
            change py + qx ≤ m at hm
            change py - qy ≤ m - (qx + qy)
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
            have h : (py + qx) + (-qx + -qy) ≤ m + (-qx + -qy) := Rat.add_le_add_right.mpr hm
            rw [Rat.add_assoc, Rat.add_comm (-qx) (-qy), ← Rat.add_assoc qx (-qy) (-qx),
                Rat.add_comm qx (-qy), Rat.add_assoc (-qy) qx (-qx), Rat.add_neg_cancel, Rat.add_zero,
                Rat.add_comm (-qy) (-qx)] at h
            exact h
        | some px =>
          rw [hxp] at hm
          cases hyp : valRaw y.1.1 with
          | none =>
            rw [hyp] at hm
            change px + qy ≤ m at hm
            change px - qx ≤ m - (qx + qy)
            rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
            have h : (px + qy) + (-qx + -qy) ≤ m + (-qx + -qy) := Rat.add_le_add_right.mpr hm
            rw [Rat.add_assoc px qy (-qx + -qy), Rat.add_comm (-qx) (-qy),
                ← Rat.add_assoc qy (-qy) (-qx), Rat.add_neg_cancel, Rat.zero_add,
                Rat.add_comm (-qy) (-qx)] at h
            exact h
          | some py =>
            rw [hyp] at hm
            change min (px + qy) (py + qx) ≤ m at hm
            change min (px - qx) (py - qy) ≤ m - (qx + qy)
            have h1 : (px - qx) + (qx + qy) = px + qy := by
              rw [Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.add_assoc (-qx) qx qy,
                  Rat.neg_add_cancel, Rat.zero_add]
            have h2 : (py - qy) + (qx + qy) = py + qx := by
              rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm qx qy, ← Rat.add_assoc (-qy) qy qx,
                  Rat.neg_add_cancel, Rat.zero_add]
            have hmin : min (px - qx) (py - qy) ≤ m - (qx + qy) := by
              if hle : px - qx ≤ py - qy then
                rw [Rat.min_def, if_pos hle]
                have hle' : px + qy ≤ py + qx := by
                  rw [← h1, ← h2]
                  exact Rat.add_le_add_right.mpr hle
                rw [Rat.min_def, if_pos hle'] at hm
                rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
                have h' : (px + qy) + -(qx + qy) ≤ m + -(qx + qy) := Rat.add_le_add_right.mpr hm
                rw [← h1, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.sub_eq_add_neg] at h'
                exact h'
              else
                rw [Rat.min_def, if_neg hle]
                have hle' : ¬ (px + qy ≤ py + qx) := by
                  intro hc; apply hle
                  have hc' : (px + qy) + -(qx + qy) ≤ (py + qx) + -(qx + qy) := Rat.add_le_add_right.mpr hc
                  rw [← h1, ← h2, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
                      Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hc'
                  exact hc'
                rw [Rat.min_def, if_neg hle'] at hm
                rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
                have h' : (py + qx) + -(qx + qy) ≤ m + -(qx + qy) := Rat.add_le_add_right.mpr hm
                rw [← h2, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.sub_eq_add_neg] at h'
                exact h'
            exact hmin

theorem fv_eq_none_iff (a : Frac) : fv a = none ↔ a = fzero := by
  induction a using Quotient.inductionOn with | _ x =>
  change subOptRat (valRaw x.1.1) (valRaw x.2.1.1) = none ↔ Quotient.mk pairSetoid x = fzero
  cases hxq : valRaw x.2.1.1 with
  | none => exact absurd ((valRaw_eq_none_iff _).mp hxq) x.2.2
  | some qx =>
    cases hxp : valRaw x.1.1 with
    | none =>
      constructor
      · intro _
        apply Quotient.sound
        have hx0 := (valRaw_eq_none_iff _).mp hxp
        change lmul x.1 lone = lmul lzero x.2.1
        rw [hx0, lzero_mul, lzero_mul]
      · intro _; rfl
    | some px =>
      constructor
      · intro h; contradiction
      · intro h
        have h' := Quotient.exact h
        change lmul x.1 lone = lmul lzero x.2.1 at h'
        rw [lmul_one, lzero_mul] at h'
        have hn := (valRaw_eq_none_iff _).mpr h'
        rw [hn] at hxp
        contradiction

def ratPuiseuxField : ValuedField where
  F := Frac
  zero := fzero
  one := fone
  add := fadd
  neg := fneg
  mul := fmul
  inv := finv
  add_assoc := fadd_assoc
  add_comm := fadd_comm
  zero_add := fzero_add
  add_left_neg := fadd_left_neg
  mul_assoc := fmul_assoc
  mul_comm := fmul_comm
  one_mul := fone_mul
  left_distrib := fleft_distrib
  mul_inv_cancel := fmul_inv_cancel
  zero_ne_one := fzero_ne_fone
  v := fv
  v_zero := fv_zero
  v_eq_none_iff := fv_eq_none_iff
  v_mul := fv_mul
  v_add_ge := fv_add_ge

end FracField

section ConcreteCounterexample

theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have h1 := (Rat.le_iff a b).mp hab
  have h2 := (Rat.lt_iff b c).mp hbc
  apply (Rat.lt_iff a c).mpr
  have hdenb : (0 : Int) < ↑b.den := Int.natCast_pos.mpr (Nat.pos_of_ne_zero b.den_nz)
  have h1' : a.num * ↑b.den * ↑c.den ≤ b.num * ↑a.den * ↑c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.natCast_pos.mpr (Nat.pos_of_ne_zero c.den_nz)))
  have h2' : b.num * ↑c.den * ↑a.den < c.num * ↑b.den * ↑a.den :=
    Int.mul_lt_mul_of_pos_right h2 (Int.natCast_pos.mpr (Nat.pos_of_ne_zero a.den_nz))
  have hstep : a.num * ↑c.den * ↑b.den < c.num * ↑a.den * ↑b.den := by
    calc a.num * ↑c.den * ↑b.den = a.num * ↑b.den * ↑c.den := Int.mul_right_comm _ _ _
      _ ≤ b.num * ↑a.den * ↑c.den := h1'
      _ = b.num * ↑c.den * ↑a.den := Int.mul_right_comm _ _ _
      _ < c.num * ↑b.den * ↑a.den := h2'
      _ = c.num * ↑a.den * ↑b.den := Int.mul_right_comm _ _ _
  exact Int.lt_of_mul_lt_mul_right hstep (Int.le_of_lt hdenb)

theorem natCast_pos_rat {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  rw [← Rat.intCast_natCast]
  apply (Rat.lt_iff 0 ((n : Int) : Rat)).mpr
  change (0 : Int) * 1 < (n : Int) * 1
  omega

theorem natCast_ne_zero_rat {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 := by
  intro h
  have hp := natCast_pos_rat hn
  rw [h] at hp
  exact Rat.lt_irrefl hp

theorem natCast_inj_rat {a b : Nat} (h : (a : Rat) = (b : Rat)) : a = b := by
  have h1 := congrArg Rat.num h
  rw [← Rat.intCast_natCast a, ← Rat.intCast_natCast b] at h1
  change (a : Int) = (b : Int) at h1
  omega

theorem natCast_mul_rat (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  rw [← Rat.intCast_natCast (a * b), ← Rat.intCast_natCast a, ← Rat.intCast_natCast b,
      Int.natCast_mul, Rat.intCast_mul]

theorem natCast_sub_rat {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  rw [← Rat.intCast_natCast (a - b), ← Rat.intCast_natCast a, ← Rat.intCast_natCast b,
      Int.natCast_sub h, Rat.intCast_sub]

theorem neg_lt_zero_rat {a : Rat} (ha : 0 < a) : -a < 0 := by
  have h : 0 + (-a) < a + (-a) := Rat.add_lt_add_right.mpr ha
  rw [Rat.zero_add, Rat.add_neg_cancel] at h
  exact h

theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  rw [← Rat.mul_one (1 : Rat)⁻¹, Rat.inv_mul_cancel 1 (by decide)]

theorem rat_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := by
    intro h
    have h1 := congrArg (· * b⁻¹) h
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one, Rat.zero_mul] at h1
    exact ha h1
  calc (a * b)⁻¹ = (a * b)⁻¹ * 1 := (Rat.mul_one _).symm
    _ = (a * b)⁻¹ * (a * (b * (b⁻¹ * a⁻¹))) := by
      congr 1
      rw [← Rat.mul_assoc b b⁻¹ a⁻¹, Rat.mul_inv_cancel b hb, Rat.one_mul, Rat.mul_inv_cancel a ha]
    _ = ((a * b)⁻¹ * (a * b)) * (b⁻¹ * a⁻¹) := by
      rw [← Rat.mul_assoc a b (b⁻¹ * a⁻¹), Rat.mul_assoc (a * b)⁻¹ (a * b) (b⁻¹ * a⁻¹)]
    _ = 1 * (b⁻¹ * a⁻¹) := by rw [Rat.inv_mul_cancel (a * b) hab]
    _ = b⁻¹ * a⁻¹ := Rat.one_mul _

def mono (e : Rat) : LPoly := ⟨[(e, 1)], by change (1 : Rat) ≠ 0; decide⟩

def xFrac (n : Nat) : Frac := fmk (mono (-pow2Rat n)) lone lzero_ne_lone.symm

theorem fv_xFrac (n : Nat) : fv (xFrac n) = some (-pow2Rat n) := by
  change subOptRat (some (-pow2Rat n)) (some 0) = some (-pow2Rat n)
  change some (-pow2Rat n - 0) = some (-pow2Rat n)
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem xFrac_0_ne : xFrac 0 ≠ fzero := by
  intro h
  have h' := Quotient.exact h
  change lmul (mono (-pow2Rat 0)) lone = lmul lzero lone at h'
  rw [lmul_one, lzero_mul] at h'
  have h1 := congrArg Subtype.val h'
  contradiction

theorem fv_xFrac_0 : fv (xFrac 0) = some (-1) := by
  rw [fv_xFrac 0]
  rfl

theorem coeffRaw_mono (e x : Rat) : coeffRaw [(e, 1)] x = if x = e then 1 else 0 := by
  unfold coeffRaw
  if hx : x = e then
    have hbeq : (e == x) = true := beq_iff_eq.mpr hx.symm
    rw [if_pos hbeq, if_pos hx]
    change (1 : Rat) + 0 = 1
    rw [Rat.add_zero]
  else
    have hbeq : ¬ ((e == x) = true) := fun h => hx (beq_iff_eq.mp h).symm
    rw [if_neg hbeq, if_neg hx]
    rfl

theorem xFrac_sq (n : Nat) : fmul (xFrac (n + 1)) (xFrac (n + 1)) = xFrac n := by
  apply Quotient.sound
  change lmul (lmul (mono (-pow2Rat (n + 1))) (mono (-pow2Rat (n + 1)))) lone =
         lmul (mono (-pow2Rat n)) (lmul lone lone)
  rw [lmul_one, lmul_one, lmul_one]
  apply lpoly_ext; intro e
  change coeffRaw (mulRaw [( -pow2Rat (n + 1), 1 )] [( -pow2Rat (n + 1), 1 )]) e =
         coeffRaw [( -pow2Rat n, 1 )] e
  rw [coeffRaw_mulRaw, List.foldr_cons, List.foldr_nil, Rat.add_zero, Rat.one_mul]
  have hsum : -pow2Rat (n + 1) + -pow2Rat (n + 1) = -pow2Rat n := by
    rw [← Rat.neg_add]
    congr 1
    change pow2Rat n / 2 + pow2Rat n / 2 = pow2Rat n
    rw [Rat.div_def, ← Rat.mul_add]
    have hhalf : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
      have h2ne : (2 : Rat) ≠ 0 := by decide
      have h11 : (1 : Rat) + 1 = (2 : Rat) := by
        rw [← Rat.intCast_one, ← Rat.intCast_add]
        rfl
      have h2 : ((1 : Rat) + 1) * (2 : Rat)⁻¹ = 1 := by
        rw [h11]
        exact Rat.mul_inv_cancel (2 : Rat) h2ne
      rw [Rat.add_mul, Rat.one_mul] at h2
      exact h2
    rw [hhalf, Rat.mul_one]
  rw [coeffRaw_mono, coeffRaw_mono]
  have hiff : e - -pow2Rat (n + 1) = -pow2Rat (n + 1) ↔ e = -pow2Rat n := by
    constructor
    · intro h
      have h1 := congrArg (· + -pow2Rat (n + 1)) h
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, hsum] at h1
      exact h1
    · intro h
      rw [h, ← hsum, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
  if he : e = -pow2Rat n then
    rw [if_pos (hiff.mpr he), if_pos he]
  else
    rw [if_neg (fun h => he (hiff.mp h)), if_neg he]

def sumMono : Nat → LPoly
  | 0 => lzero
  | k + 1 => ladd (sumMono k) (mono (-pow2Rat k))

theorem sumK_xFrac (k : Nat) :
    sumK ratPuiseuxField k xFrac = fmk (sumMono k) lone lzero_ne_lone.symm := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change fadd (sumK ratPuiseuxField k xFrac) (xFrac k) =
      fmk (ladd (sumMono k) (mono (-pow2Rat k))) lone lzero_ne_lone.symm
    rw [ih]
    apply Quotient.sound
    change lmul (ladd (lmul (sumMono k) lone) (lmul (mono (-pow2Rat k)) lone)) lone =
           lmul (ladd (sumMono k) (mono (-pow2Rat k))) (lmul lone lone)
    simp only [lmul_one]

theorem pow2Rat_succ_lt (n : Nat) : pow2Rat (n + 1) < pow2Rat n := by
  change pow2Rat n / 2 < pow2Rat n
  have hp : 0 < pow2Rat n := pow2Rat_pos n
  rw [Rat.div_def]
  have hhalf : (2 : Rat)⁻¹ < 1 := by
    have h1 : (1 : Rat) < 2 := by decide
    have h2 : (0 : Rat) < 2 := by decide
    have h2ne : (2 : Rat) ≠ 0 := by decide
    have h3 : (2 : Rat)⁻¹ * 2 = 1 := Rat.inv_mul_cancel (2 : Rat) h2ne
    rw [← h3]
    have h4 : (2 : Rat)⁻¹ * 1 < (2 : Rat)⁻¹ * 2 :=
      Rat.mul_lt_mul_of_pos_left h1 (Rat.inv_pos.mpr h2)
    rw [Rat.mul_one] at h4
    exact h4
  have h5 := Rat.mul_lt_mul_of_pos_left hhalf hp
  rw [Rat.mul_one] at h5
  exact h5

theorem pow2Rat_lt_of_lt {i j : Nat} (h : i < j) : pow2Rat j < pow2Rat i := by
  induction j with
  | zero => contradiction
  | succ k ih =>
    cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with
    | inl hlt => exact rat_lt_of_lt_of_le (pow2Rat_succ_lt k) (Rat.le_of_lt (ih hlt))
    | inr heq => rw [heq]; exact pow2Rat_succ_lt k

theorem coeffRaw_eq_zero_of_not_mem {l : List (Rat × Rat)} {x : Rat}
    (h : ∀ t ∈ l, t.1 ≠ x) : coeffRaw l x = 0 := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    have hne : t.1 ≠ x := h t (List.Mem.head ts)
    have hbeq : ¬ ((t.1 == x) = true) := fun hb => hne (beq_iff_eq.mp hb)
    have htail : ∀ s ∈ ts, s.1 ≠ x := fun s hs => h s (List.Mem.tail t hs)
    unfold coeffRaw
    rw [if_neg hbeq]
    exact ih htail

theorem coeffRaw_lmul_mono_tail {qs : List (Rat × Rat)} {vq0 N : Rat}
    (ht : ∀ t ∈ qs, vq0 < t.1) :
    qs.foldr (fun t acc => t.2 * coeffRaw [( -N, 1 )] (vq0 - N - t.1) + acc) 0 = 0 := by
  induction qs with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldr_cons]
    have hlt : vq0 < t.1 := ht t (List.Mem.head ts)
    have hne : vq0 - N - t.1 ≠ -N := by
      intro heq
      have h1 : vq0 - t.1 = 0 := by
        have h2 := congrArg (· + N) heq
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.add_assoc vq0 (-N) (-t.1), Rat.add_comm (-N) (-t.1),
            ← Rat.add_assoc vq0 (-t.1) (-N), Rat.add_assoc (vq0 + -t.1) (-N) N,
            Rat.neg_add_cancel, Rat.add_zero] at h2
        rw [← Rat.sub_eq_add_neg] at h2
        exact h2
      have h2 : vq0 = t.1 := by
        have h3 := congrArg (· + t.1) h1
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h3
        exact h3
      rw [h2] at hlt
      exact Rat.lt_irrefl hlt
    rw [coeffRaw_mono, if_neg hne, Rat.mul_zero, Rat.zero_add]
    exact ih (fun s hs => ht s (List.Mem.tail t hs))

theorem canon_head_ne_and_tail {e c : Rat} {qs : List (Rat × Rat)}
    (hc : IsCanonPoly ((e, c) :: qs)) : c ≠ 0 ∧ ∀ t ∈ qs, e < t.1 := by
  induction qs generalizing e c with
  | nil => exact ⟨hc, fun _ h => nomatch h⟩
  | cons s ss ih =>
    unfold IsCanonPoly at hc
    refine ⟨hc.1, fun t ht => ?_⟩
    have ihs := ih hc.2.2
    cases ht with
    | head => exact hc.2.1
    | tail _ hss => exact rat_lt_of_lt_of_le hc.2.1 (Rat.le_of_lt (ihs.2 t hss))

theorem coeffRaw_lmul_mono_at {q : LPoly} {vq0 c0 : Rat} {qs : List (Rat × Rat)}
    (hq : q.1 = (vq0, c0) :: qs) (N : Rat) :
    coeffRaw (lmul q (mono (-N))).1 (vq0 - N) = c0 := by
  change coeffRaw (mulRaw q.1 [( -N, 1 )]) (vq0 - N) = c0
  rw [coeffRaw_mulRaw, hq, List.foldr_cons]
  have hc := q.2
  rw [hq] at hc
  have hlt := (canon_head_ne_and_tail hc).2
  rw [coeffRaw_lmul_mono_tail hlt, Rat.add_zero]
  have heq : vq0 - N - vq0 = -N := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_comm vq0 (-N), Rat.add_assoc,
        Rat.add_neg_cancel, Rat.add_zero]
  rw [heq, coeffRaw_mono, if_pos rfl, Rat.mul_one]

theorem coeffRaw_lmul_sumMono_ne {q : LPoly} {N : Nat} {e : Rat}
    (h : coeffRaw (lmul q (sumMono N)).1 e ≠ 0) :
    ∃ t ∈ q.1, ∃ i < N, e = t.1 - pow2Rat i := by
  induction N with
  | zero =>
    have hz : lmul q (sumMono 0) = lzero := lmul_zero q
    rw [hz] at h
    exact absurd rfl h
  | succ k ih =>
    have hadd : lmul q (sumMono (k + 1)) = ladd (lmul q (sumMono k)) (lmul q (mono (-pow2Rat k))) := by
      change lmul q (ladd (sumMono k) (mono (-pow2Rat k))) = _
      exact lleft_distrib q (sumMono k) (mono (-pow2Rat k))
    rw [hadd] at h
    change coeffRaw (mergeAdd (lmul q (sumMono k)).1 (lmul q (mono (-pow2Rat k))).1) e ≠ 0 at h
    rw [coeffRaw_mergeAdd] at h
    if h1 : coeffRaw (lmul q (sumMono k)).1 e = 0 then
      have h2 : coeffRaw (lmul q (mono (-pow2Rat k))).1 e ≠ 0 := by
        intro h2z; rw [h1, h2z, Rat.add_zero] at h; exact h rfl
      change coeffRaw (mulRaw q.1 [( -pow2Rat k, 1 )]) e ≠ 0 at h2
      rw [coeffRaw_mulRaw] at h2
      have hex : ∃ t ∈ q.1, coeffRaw [( -pow2Rat k, 1 )] (e - t.1) ≠ 0 := by
        have aux : ∀ ql : List (Rat × Rat),
            ql.foldr (fun t acc => t.2 * coeffRaw [( -pow2Rat k, 1 )] (e - t.1) + acc) 0 ≠ 0 →
            ∃ t ∈ ql, coeffRaw [( -pow2Rat k, 1 )] (e - t.1) ≠ 0 := by
          intro ql hql
          induction ql with
          | nil => exact absurd rfl hql
          | cons t ts iht =>
            rw [List.foldr_cons] at hql
            if ht : coeffRaw [( -pow2Rat k, 1 )] (e - t.1) = 0 then
              rw [ht, Rat.mul_zero, Rat.zero_add] at hql
              rcases iht hql with ⟨s, hs, hcs⟩
              exact ⟨s, List.Mem.tail t hs, hcs⟩
            else
              exact ⟨t, List.Mem.head ts, ht⟩
        exact aux q.1 h2
      rcases hex with ⟨t, ht, hc⟩
      rw [coeffRaw_mono] at hc
      if heq : e - t.1 = -pow2Rat k then
        have he : e = t.1 - pow2Rat k := by
          have h3 := congrArg (· + t.1) heq
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero,
              Rat.add_comm, ← Rat.sub_eq_add_neg] at h3
          exact h3
        exact ⟨t, ht, k, Nat.lt_succ_self k, he⟩
      else
        rw [if_neg heq] at hc
        exact absurd rfl hc
    else
      rcases ih h1 with ⟨t, ht, i, hi, he⟩
      exact ⟨t, ht, i, Nat.lt_succ_of_lt hi, he⟩

theorem avoid_list_below (l : List (Rat × Rat)) (vq0 : Rat) :
    ∃ Np : Nat, ∀ N ≥ Np, ∀ t ∈ l, t.1 ≠ vq0 - pow2Rat N := by
  induction l with
  | nil => exact ⟨0, fun _ _ _ h => nomatch h⟩
  | cons t ts ih =>
    rcases ih with ⟨N1, hN1⟩
    if hlt : t.1 < vq0 then
      have hpos : 0 < vq0 - t.1 := by
        rw [Rat.sub_eq_add_neg]
        have h : t.1 + (-t.1) < vq0 + (-t.1) := Rat.add_lt_add_right.mpr hlt
        rw [Rat.add_neg_cancel] at h
        exact h
      rcases pow2Rat_lt_of_pos (vq0 - t.1) hpos with ⟨Nt, hNt⟩
      refine ⟨max N1 Nt, fun N hN s hs => ?_⟩
      cases hs with
      | head =>
        have hle : pow2Rat N ≤ pow2Rat Nt := pow2Rat_antitone (Nat.le_trans (Nat.le_max_right N1 Nt) hN)
        have hlt2 : pow2Rat N < vq0 - t.1 := rat_lt_of_le_of_lt hle hNt
        intro heq
        have h1 : t.1 + pow2Rat N = vq0 := by
          have h2 := congrArg (· + pow2Rat N) heq
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h2
          exact h2
        have h2 : vq0 - t.1 = pow2Rat N := by
          have h3 := congrArg (· + -t.1) h1
          rw [Rat.add_comm t.1 (pow2Rat N), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero,
              ← Rat.sub_eq_add_neg] at h3
          exact h3.symm
        rw [h2] at hlt2
        exact Rat.lt_irrefl hlt2
      | tail _ hss =>
        exact hN1 N (Nat.le_trans (Nat.le_max_left N1 Nt) hN) s hss
    else
      refine ⟨N1, fun N hN s hs => ?_⟩
      cases hs with
      | head =>
        intro heq
        apply hlt
        rw [heq, Rat.sub_eq_add_neg]
        have h : vq0 + (-pow2Rat N) < vq0 + 0 :=
          Rat.add_lt_add_left.mpr (neg_lt_zero_rat (pow2Rat_pos N))
        rw [Rat.add_zero] at h
        exact h
      | tail _ hss => exact hN1 N hN s hss

theorem dvd_of_odd_mul_dvd {a b N : Nat} (ha : a % 2 = 1) (hd : 2 ^ N ∣ a * b) : 2 ^ N ∣ b := by
  induction N generalizing b with
  | zero => exact Nat.one_dvd b
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2] at hd
    have h2 : 2 ∣ a * b := Nat.dvd_trans ⟨2 ^ k, rfl⟩ hd
    have hb2 : 2 ∣ b := by
      have hm : (a * b) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
      rw [Nat.mul_mod, ha, Nat.one_mul, Nat.mod_mod] at hm
      exact Nat.dvd_of_mod_eq_zero hm
    rcases hb2 with ⟨b', rfl⟩
    have hd' : 2 ^ k ∣ a * b' := by
      rcases hd with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hmul : 2 * (a * b') = 2 * (2 ^ k * m) := by
        calc 2 * (a * b') = a * (2 * b') := (Nat.mul_left_comm a 2 b').symm
          _ = (2 * 2 ^ k) * m := hm
          _ = 2 * (2 ^ k * m) := Nat.mul_assoc 2 (2 ^ k) m
      exact Nat.mul_left_cancel (by decide : 0 < 2) hmul
    rcases ih hd' with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, hq]
    exact (Nat.mul_assoc 2 (2 ^ k) q).symm

theorem pow2Rat_eq_nat (n : Nat) : pow2Rat n = (1 : Rat) / ((2 ^ n : Nat) : Rat) := by
  induction n with
  | zero =>
    change (1 : Rat) = 1 / ((1 : Nat) : Rat)
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1, Rat.div_def, Rat.one_mul, rat_inv_one]
  | succ k ih =>
    change pow2Rat k / 2 = 1 / ((2 ^ (k + 1) : Nat) : Rat)
    rw [ih, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
    have h2k_ne : ((2 ^ k : Nat) : Rat) ≠ 0 := natCast_ne_zero_rat (Nat.pow_pos (by decide : 0 < 2))
    have h2_ne : (2 : Rat) ≠ 0 := by decide
    have h2r : ((2 : Nat) : Rat) = 2 := by rw [← Rat.intCast_natCast]; rfl
    rw [Nat.pow_succ, natCast_mul_rat, h2r, rat_mul_inv h2k_ne h2_ne, Rat.mul_comm]

theorem avoid_q_diff (l : List (Rat × Rat)) (vq0 : Rat) :
    ∃ Nq : Nat, ∀ N ≥ Nq, ∀ t ∈ l, ∀ i < N, vq0 - pow2Rat N ≠ t.1 - pow2Rat i := by
  induction l with
  | nil => exact ⟨0, fun _ _ _ h => nomatch h⟩
  | cons t ts ih =>
    rcases ih with ⟨N1, hN1⟩
    if hlt : vq0 < t.1 then
      let d : Rat := t.1 - vq0
      have hdpos : 0 < d := by
        change 0 < t.1 - vq0
        rw [Rat.sub_eq_add_neg]
        have h : vq0 + (-vq0) < t.1 + (-vq0) := Rat.add_lt_add_right.mpr hlt
        rw [Rat.add_neg_cancel] at h
        exact h
      refine ⟨max N1 d.den, fun N hN s hs i hi => ?_⟩
      cases hs with
      | head =>
        intro heq
        have hdiff : pow2Rat i - pow2Rat N = d := by
          have h1 := congrArg (· + pow2Rat i - vq0) heq
          change (vq0 - pow2Rat N) + pow2Rat i - vq0 = (t.1 - pow2Rat i) + pow2Rat i - vq0 at h1
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg] at h1
          rw [Rat.add_assoc vq0 (-pow2Rat N) (pow2Rat i), Rat.add_comm vq0 (-pow2Rat N + pow2Rat i),
              Rat.add_assoc (-pow2Rat N + pow2Rat i) vq0 (-vq0), Rat.add_neg_cancel, Rat.add_zero,
              Rat.add_comm (-pow2Rat N) (pow2Rat i)] at h1
          rw [Rat.add_assoc t.1 (-pow2Rat i) (pow2Rat i), Rat.neg_add_cancel, Rat.add_zero] at h1
          rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at h1
          exact h1
        rw [pow2Rat_eq_nat i, pow2Rat_eq_nat N] at hdiff
        have h2N_pos : ((2 ^ N : Nat) : Rat) ≠ 0 := natCast_ne_zero_rat (Nat.pow_pos (by decide : 0 < 2))
        have hden_pos : 0 < d.den := Nat.pos_of_ne_zero d.den_nz
        have h2N_split : 2 ^ N = 2 ^ i * 2 ^ (N - i) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
        have hsub : (1 : Rat) / ((2 ^ i : Nat) : Rat) - (1 : Rat) / ((2 ^ N : Nat) : Rat) =
            (((2 ^ (N - i) - 1 : Nat) : Rat)) / ((2 ^ N : Nat) : Rat) := by
          have hle1 : 1 ≤ 2 ^ (N - i) := Nat.pow_pos (by decide : 0 < 2)
          have h1r : ((1 : Nat) : Rat) = 1 := rfl
          have hcast_sub : ((2 ^ (N - i) - 1 : Nat) : Rat) = ((2 ^ (N - i) : Nat) : Rat) - 1 := by
            rw [natCast_sub_rat hle1, h1r]
          rw [hcast_sub, h2N_split, natCast_mul_rat]
          have h2i_ne : ((2 ^ i : Nat) : Rat) ≠ 0 := natCast_ne_zero_rat (Nat.pow_pos (by decide : 0 < 2))
          have h2k_ne : ((2 ^ (N - i) : Nat) : Rat) ≠ 0 := natCast_ne_zero_rat (Nat.pow_pos (by decide : 0 < 2))
          rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.one_mul]
          congr 1
          rw [rat_mul_inv h2i_ne h2k_ne, ← Rat.mul_assoc,
              Rat.mul_inv_cancel ((2 ^ (N - i) : Nat) : Rat) h2k_ne, Rat.one_mul]
        rw [hsub] at hdiff
        have hcross := congrArg (· * ((2 ^ N : Nat) : Rat) * (d.den : Rat)) hdiff
        rw [Rat.div_def, Rat.mul_assoc _ (((2 ^ N : Nat) : Rat)⁻¹) ((2 ^ N : Nat) : Rat),
            Rat.inv_mul_cancel ((2 ^ N : Nat) : Rat) h2N_pos, Rat.mul_one] at hcross
        rw [Rat.mul_assoc d ((2 ^ N : Nat) : Rat) (d.den : Rat),
            Rat.mul_comm ((2 ^ N : Nat) : Rat) (d.den : Rat),
            ← Rat.mul_assoc d (d.den : Rat) ((2 ^ N : Nat) : Rat), rat_mul_den_eq_num d] at hcross
        have hdnum_pos : (0 : Int) < d.num := by
          have h1 := (Rat.lt_iff 0 d).mp hdpos
          change (0 : Int) * ↑d.den < d.num * (1 : Int) at h1
          rw [Int.zero_mul, Int.mul_one] at h1
          exact h1
        have hnat_eq : (2 ^ (N - i) - 1) * d.den = d.num.toNat * 2 ^ N := by
          have hLHS : (((2 ^ (N - i) - 1) * d.den : Nat) : Rat) =
              ((2 ^ (N - i) - 1 : Nat) : Rat) * (d.den : Rat) := natCast_mul_rat _ _
          have hRHS : ((d.num.toNat * 2 ^ N : Nat) : Rat) = (d.num : Rat) * ((2 ^ N : Nat) : Rat) := by
            rw [natCast_mul_rat]
            congr 1
            have hnn : (d.num.toNat : Int) = d.num := Int.toNat_of_nonneg (Int.le_of_lt hdnum_pos)
            rw [← Rat.intCast_natCast, hnn]
          rw [← hLHS, ← hRHS] at hcross
          exact natCast_inj_rat hcross
        have hodd : (2 ^ (N - i) - 1) % 2 = 1 := by
          have hpos : 0 < N - i := Nat.sub_pos_of_lt hi
          have h1 : N - i = (N - i - 1) + 1 := (Nat.sub_add_cancel hpos).symm
          have hpow : 2 ^ (N - i) = 2 * 2 ^ (N - i - 1) := by
            conv => lhs; rw [h1, Nat.pow_succ, Nat.mul_comm]
          have hgt0 : 0 < 2 ^ (N - i - 1) := Nat.pow_pos (by decide : 0 < 2)
          omega
        have hdvd : 2 ^ N ∣ d.den := dvd_of_odd_mul_dvd hodd ⟨d.num.toNat, by rw [hnat_eq, Nat.mul_comm]⟩
        have hle_den : 2 ^ N ≤ d.den := Nat.le_of_dvd hden_pos hdvd
        have hlt_pow : d.den < 2 ^ N :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right N1 d.den) hN) (nat_lt_two_pow N)
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle_den hlt_pow)
      | tail _ hss =>
        exact hN1 N (Nat.le_trans (Nat.le_max_left N1 d.den) hN) s hss i hi
    else
      refine ⟨N1, fun N hN s hs i hi => ?_⟩
      cases hs with
      | head =>
        intro heq
        have hle : t.1 ≤ vq0 := Rat.not_lt.mp hlt
        have hpow_lt : pow2Rat N < pow2Rat i := pow2Rat_lt_of_lt hi
        have h1 : t.1 - pow2Rat i < vq0 - pow2Rat N := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
          have hneg : -pow2Rat i < -pow2Rat N := Rat.neg_lt_neg_iff.mpr hpow_lt
          have hstep1 : t.1 + (-pow2Rat i) ≤ vq0 + (-pow2Rat i) := Rat.add_le_add_right.mpr hle
          have hstep2 : vq0 + (-pow2Rat i) < vq0 + (-pow2Rat N) := Rat.add_lt_add_left.mpr hneg
          exact rat_lt_of_le_of_lt hstep1 hstep2
        rw [heq] at h1
        exact Rat.lt_irrefl h1
      | tail _ hss => exact hN1 N hN s hss i hi

theorem coeffRaw_lt_valRaw {l : List (Rat × Rat)} (hl : IsCanonPoly l) {v e : Rat}
    (hv : valRaw l = some v) (he : e < v) : coeffRaw l e = 0 := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    change some x.1 = some v at hv
    injection hv with hxv
    rw [← hxv] at he
    have hlt_tail : ∀ s ∈ (x :: xs), e < s.1 := by
      intro s hs
      cases hs with
      | head => exact he
      | tail _ hss =>
        exact rat_lt_of_lt_of_le he (Rat.le_of_lt ((canon_head_ne_and_tail hl).2 s hss))
    exact coeffRaw_eq_zero_of_not_mem (fun s hs => (Rat.ne_of_lt (hlt_tail s hs)).symm)

def ratPuiseuxCounterexample : CounterexampleData ratPuiseuxField where
  x := xFrac
  x0_ne := xFrac_0_ne
  v_x0 := fv_xFrac_0
  x_sq := xFrac_sq
  no_limit := by
    rintro ⟨y, hy⟩
    induction y using Quotient.inductionOn with | _ yp =>
    rcases yp with ⟨p, q, hq⟩
    cases hq_list : q.1 with
    | nil => exact absurd (Subtype.ext hq_list) hq
    | cons q0 qs =>
      rcases q0 with ⟨vq0, c0⟩
      have hc0 : c0 ≠ 0 := by
        have hc := q.2
        rw [hq_list] at hc
        exact (canon_head_ne_and_tail hc).1
      have hvq : valRaw q.1 = some vq0 := by
        rw [hq_list]; rfl
      rcases avoid_list_below p.1 vq0 with ⟨Np, hNp⟩
      rcases avoid_q_diff q.1 vq0 with ⟨Nq, hNq⟩
      let N := max Np Nq + 1
      have hNpN : Np ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
      have hNqN : Nq ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
      have hle := hy (N + 1)
      change leVal (fv (xFrac (N + 1))) (fv (fadd (fmk p q hq) (fneg (sumK ratPuiseuxField (N + 1) xFrac)))) at hle
      rw [fv_xFrac (N + 1), sumK_xFrac (N + 1)] at hle
      let num : LPoly := ladd p (lneg (lmul q (sumMono (N + 1))))
      have heq_frac : fadd (fmk p q hq) (fneg (fmk (sumMono (N + 1)) lone lzero_ne_lone.symm)) =
          fmk num q hq := by
        apply Quotient.sound
        change lmul (ladd (lmul p lone) (lmul (lneg (sumMono (N + 1))) q)) q =
               lmul (ladd p (lneg (lmul q (sumMono (N + 1))))) (lmul q lone)
        rw [lmul_one, lmul_one, lneg_mul, lmul_comm (sumMono (N + 1)) q, ← lneg_mul]
      rw [heq_frac] at hle
      change leVal (some (-pow2Rat (N + 1))) (subOptRat (valRaw num.1) (valRaw q.1)) at hle
      rw [hvq] at hle
      have hnum_zero_at : coeffRaw num.1 (vq0 - pow2Rat N) = 0 := by
        have hlt_e : vq0 - pow2Rat N < vq0 - pow2Rat (N + 1) := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
          exact Rat.add_lt_add_left.mpr (Rat.neg_lt_neg_iff.mpr (pow2Rat_succ_lt N))
        cases hvn : valRaw num.1 with
        | none =>
          have hn0 : num = lzero := (valRaw_eq_none_iff num).mp hvn
          rw [hn0]; rfl
        | some vn =>
          rw [hvn] at hle
          change -pow2Rat (N + 1) ≤ vn - vq0 at hle
          have hle2 : vq0 - pow2Rat (N + 1) ≤ vn := by
            have h1 : vq0 + (-pow2Rat (N + 1)) ≤ vq0 + (vn - vq0) := Rat.add_le_add_left.mpr hle
            rw [← Rat.sub_eq_add_neg vq0 (pow2Rat (N + 1)), Rat.sub_eq_add_neg vn vq0,
                Rat.add_comm vn (-vq0), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add] at h1
            exact h1
          exact coeffRaw_lt_valRaw num.2 hvn (rat_lt_of_lt_of_le hlt_e hle2)
      have hp_zero : coeffRaw p.1 (vq0 - pow2Rat N) = 0 :=
        coeffRaw_eq_zero_of_not_mem (hNp N hNpN)
      have hsumN_zero : coeffRaw (lmul q (sumMono N)).1 (vq0 - pow2Rat N) = 0 := by
        if hz : coeffRaw (lmul q (sumMono N)).1 (vq0 - pow2Rat N) = 0 then exact hz
        else
          rcases coeffRaw_lmul_sumMono_ne hz with ⟨t, ht, i, hi, heq⟩
          exact absurd heq (hNq N hNqN t ht i hi)
      have hnum_val : coeffRaw num.1 (vq0 - pow2Rat N) = -c0 := by
        change coeffRaw (mergeAdd p.1 (negRaw (mulRaw q.1 (sumMono (N + 1)).1))) (vq0 - pow2Rat N) = -c0
        rw [coeffRaw_mergeAdd, hp_zero, Rat.zero_add, coeffRaw_negRaw]
        have hsplit : lmul q (sumMono (N + 1)) = ladd (lmul q (sumMono N)) (lmul q (mono (-pow2Rat N))) := by
          change lmul q (ladd (sumMono N) (mono (-pow2Rat N))) = _
          exact lleft_distrib q (sumMono N) (mono (-pow2Rat N))
        change -coeffRaw (lmul q (sumMono (N + 1))).1 (vq0 - pow2Rat N) = -c0
        rw [hsplit]
        change -coeffRaw (mergeAdd (lmul q (sumMono N)).1 (lmul q (mono (-pow2Rat N))).1) (vq0 - pow2Rat N) = -c0
        rw [coeffRaw_mergeAdd, hsumN_zero, Rat.zero_add, coeffRaw_lmul_mono_at hq_list (pow2Rat N)]
      rw [hnum_val] at hnum_zero_at
      apply hc0
      have hneg0 : -(-c0) = -(0 : Rat) := congrArg (-·) hnum_zero_at
      rw [Rat.neg_neg, Rat.neg_zero] at hneg0
      exact hneg0

end ConcreteCounterexample

section ConcreteDiscretePositive

def IsIntPoly (l : List (Rat × Rat)) : Prop :=
  ∀ t ∈ l, ∃ k : Int, t.1 = (k : Rat)

theorem isIntPoly_nil : IsIntPoly [] := fun _ h => nomatch h

theorem isIntPoly_lone : IsIntPoly lone.1 := by
  intro t ht
  change t ∈ [(0, (1 : Rat))] at ht
  cases ht with
  | head => exact ⟨0, rfl⟩
  | tail _ h => contradiction

theorem isIntPoly_mono_int (k : Int) : IsIntPoly (mono (k : Rat)).1 := by
  intro t ht
  change t ∈ [((k : Rat), (1 : Rat))] at ht
  cases ht with
  | head => exact ⟨k, rfl⟩
  | tail _ h => contradiction

theorem isIntPoly_mergeAdd {p q : List (Rat × Rat)} (hp : IsIntPoly p) (hq : IsIntPoly q) :
    IsIntPoly (mergeAdd p q) := by
  induction p generalizing q with
  | nil => unfold mergeAdd; exact hq
  | cons a as iha =>
    induction q with
    | nil => unfold mergeAdd; exact hp
    | cons b bs ihb =>
      intro t ht
      unfold mergeAdd at ht
      if hlt : a.1 < b.1 then
        rw [if_pos hlt] at ht
        cases ht with
        | head => exact hp a (List.Mem.head as)
        | tail _ hts => exact iha (fun s hs => hp s (List.Mem.tail a hs)) hq t hts
      else if hgt : b.1 < a.1 then
        rw [if_neg hlt, if_pos hgt] at ht
        cases ht with
        | head => exact hq b (List.Mem.head bs)
        | tail _ hts => exact ihb (fun s hs => hq s (List.Mem.tail b hs)) t hts
      else
        rw [if_neg hlt, if_neg hgt] at ht
        if hz : (a.2 + b.2 == 0) = true then
          rw [if_pos hz] at ht
          exact iha (fun s hs => hp s (List.Mem.tail a hs)) (fun s hs => hq s (List.Mem.tail b hs)) t ht
        else
          rw [if_neg hz] at ht
          cases ht with
          | head => exact hp a (List.Mem.head as)
          | tail _ hts =>
            exact iha (fun s hs => hp s (List.Mem.tail a hs)) (fun s hs => hq s (List.Mem.tail b hs)) t hts

theorem isIntPoly_negRaw {p : List (Rat × Rat)} (hp : IsIntPoly p) : IsIntPoly (negRaw p) := by
  induction p with
  | nil => exact isIntPoly_nil
  | cons a as ih =>
    intro t ht
    unfold negRaw at ht
    cases ht with
    | head => exact hp a (List.Mem.head as)
    | tail _ hts => exact ih (fun s hs => hp s (List.Mem.tail a hs)) t hts

theorem isIntPoly_mulTermRaw {e c : Rat} (he : ∃ k : Int, e = (k : Rat)) {q : List (Rat × Rat)}
    (hq : IsIntPoly q) : IsIntPoly (mulTermRaw (e, c) q) := by
  unfold mulTermRaw
  if hc : (c == 0) = true then
    rw [if_pos hc]
    exact isIntPoly_nil
  else
    rw [if_neg hc]
    intro t ht
    rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    rcases he with ⟨ke, rfl⟩
    rcases hq s hs with ⟨ks, hks⟩
    refine ⟨ke + ks, ?_⟩
    change (ke : Rat) + s.1 = ((ke + ks : Int) : Rat)
    rw [hks, Rat.intCast_add]

theorem isIntPoly_mulRaw {p q : List (Rat × Rat)} (hp : IsIntPoly p) (hq : IsIntPoly q) :
    IsIntPoly (mulRaw p q) := by
  induction p with
  | nil => exact isIntPoly_nil
  | cons a as ih =>
    unfold mulRaw
    exact isIntPoly_mergeAdd (isIntPoly_mulTermRaw (e := a.1) (c := a.2) (hp a (List.Mem.head as)) hq)
      (ih (fun s hs => hp s (List.Mem.tail a hs)))

def IsIntFrac (a : Frac) : Prop :=
  ∃ p q hq, IsIntPoly p.1 ∧ IsIntPoly q.1 ∧ a = fmk p q hq

abbrev IntFrac := { a : Frac // IsIntFrac a }

def ifzero : IntFrac := ⟨fzero, lzero, lone, lzero_ne_lone.symm, isIntPoly_nil, isIntPoly_lone, rfl⟩
def ifone : IntFrac := ⟨fone, lone, lone, lzero_ne_lone.symm, isIntPoly_lone, isIntPoly_lone, rfl⟩

def ifadd (a b : IntFrac) : IntFrac := ⟨fadd a.1 b.1, by
  rcases a.2 with ⟨pa, qa, hqa, hpa, hqa_int, ha_eq⟩
  rcases b.2 with ⟨pb, qb, hqb, hpb, hqb_int, hb_eq⟩
  refine ⟨ladd (lmul pa qb) (lmul pb qa), lmul qa qb, lmul_ne_zero hqa hqb, ?_, ?_, ?_⟩
  · exact isIntPoly_mergeAdd (isIntPoly_mulRaw hpa hqb_int) (isIntPoly_mulRaw hpb hqa_int)
  · exact isIntPoly_mulRaw hqa_int hqb_int
  · rw [ha_eq, hb_eq]; rfl⟩

def ifneg (a : IntFrac) : IntFrac := ⟨fneg a.1, by
  rcases a.2 with ⟨pa, qa, hqa, hpa, hqa_int, ha_eq⟩
  refine ⟨lneg pa, qa, hqa, isIntPoly_negRaw hpa, hqa_int, ?_⟩
  rw [ha_eq]; rfl⟩

def ifmul (a b : IntFrac) : IntFrac := ⟨fmul a.1 b.1, by
  rcases a.2 with ⟨pa, qa, hqa, hpa, hqa_int, ha_eq⟩
  rcases b.2 with ⟨pb, qb, hqb, hpb, hqb_int, hb_eq⟩
  refine ⟨lmul pa pb, lmul qa qb, lmul_ne_zero hqa hqb, isIntPoly_mulRaw hpa hpb, isIntPoly_mulRaw hqa_int hqb_int, ?_⟩
  rw [ha_eq, hb_eq]; rfl⟩

def ifinv (a : IntFrac) : IntFrac := ⟨finv a.1, by
  rcases a.2 with ⟨pa, qa, hqa, hpa, hqa_int, ha_eq⟩
  if hp0 : pa = lzero then
    refine ⟨lzero, lone, lzero_ne_lone.symm, isIntPoly_nil, isIntPoly_lone, ?_⟩
    rw [ha_eq]
    change (if h : pa = lzero then fzero else fmk qa pa h) = fzero
    rw [dif_pos hp0]
  else
    refine ⟨qa, pa, hp0, hqa_int, hpa, ?_⟩
    rw [ha_eq]
    change (if h : pa = lzero then fzero else fmk qa pa h) = fmk qa pa hp0
    rw [dif_neg hp0]⟩

def ratDiscreteField : ValuedField where
  F := IntFrac
  zero := ifzero
  one := ifone
  add := ifadd
  neg := ifneg
  mul := ifmul
  inv := ifinv
  add_assoc := fun a b c => Subtype.ext (fadd_assoc a.1 b.1 c.1)
  add_comm := fun a b => Subtype.ext (fadd_comm a.1 b.1)
  zero_add := fun a => Subtype.ext (fzero_add a.1)
  add_left_neg := fun a => Subtype.ext (fadd_left_neg a.1)
  mul_assoc := fun a b c => Subtype.ext (fmul_assoc a.1 b.1 c.1)
  mul_comm := fun a b => Subtype.ext (fmul_comm a.1 b.1)
  one_mul := fun a => Subtype.ext (fone_mul a.1)
  left_distrib := fun a b c => Subtype.ext (fleft_distrib a.1 b.1 c.1)
  mul_inv_cancel := fun a ha => Subtype.ext (fmul_inv_cancel a.1 (fun h => ha (Subtype.ext h)))
  zero_ne_one := fun h => fzero_ne_fone (congrArg Subtype.val h)
  v := fun a => fv a.1
  v_zero := fv_zero
  v_eq_none_iff := fun a => by
    constructor
    · intro h; exact Subtype.ext ((fv_eq_none_iff a.1).mp h)
    · intro h; rw [h]; exact fv_zero
  v_mul := fun a b => fv_mul a.1 b.1
  v_add_ge := fun a b => fv_add_ge a.1 b.1

def uDiscrete : ratDiscreteField.F :=
  ⟨fmk (mono (1 : Rat)) lone lzero_ne_lone.symm,
   mono (1 : Rat), lone, lzero_ne_lone.symm, isIntPoly_mono_int 1, isIntPoly_lone, rfl⟩

theorem uDiscrete_ne_zero : uDiscrete ≠ ratDiscreteField.zero := by
  intro h
  have h1 := congrArg Subtype.val h
  have h2 := Quotient.exact h1
  change lmul (mono 1) lone = lmul lzero lone at h2
  rw [lmul_one, lzero_mul] at h2
  have h3 := congrArg Subtype.val h2
  contradiction

theorem uDiscrete_v : ratDiscreteField.v uDiscrete = some 1 := by
  change subOptRat (some (1 : Rat)) (some 0) = some 1
  change some ((1 : Rat) - 0) = some 1
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem ratDiscrete_discrete :
    ∀ a : ratDiscreteField.F, a ≠ ratDiscreteField.zero → ∃ k : Int, ratDiscreteField.v a = some (k : Rat) := by
  intro a ha
  rcases a.2 with ⟨p, q, hq, hp_int, hq_int, ha_eq⟩
  have hp0 : p ≠ lzero := by
    intro hpz
    apply ha
    apply Subtype.ext
    rw [ha_eq]
    apply Quotient.sound
    change lmul p lone = lmul lzero q
    rw [hpz, lzero_mul, lzero_mul]
  cases hp_list : p.1 with
  | nil => exact absurd (Subtype.ext hp_list) hp0
  | cons tp ps =>
    cases hq_list : q.1 with
    | nil => exact absurd (Subtype.ext hq_list) hq
    | cons tq qs =>
      have hkp : ∃ kp : Int, tp.1 = (kp : Rat) := hp_int tp (by rw [hp_list]; exact List.Mem.head ps)
      have hkq : ∃ kq : Int, tq.1 = (kq : Rat) := hq_int tq (by rw [hq_list]; exact List.Mem.head qs)
      rcases hkp with ⟨kp, hkp_eq⟩
      rcases hkq with ⟨kq, hkq_eq⟩
      refine ⟨kp - kq, ?_⟩
      change fv a.1 = some (((kp - kq : Int) : Rat))
      rw [ha_eq]
      change subOptRat (valRaw p.1) (valRaw q.1) = some (((kp - kq : Int) : Rat))
      rw [hp_list, hq_list]
      change some (tp.1 - tq.1) = some (((kp - kq : Int) : Rat))
      rw [hkp_eq, hkq_eq, Rat.intCast_sub]

theorem powK_ne_zero (K : ValuedField) {u : K.F} (hu : u ≠ K.zero) : ∀ k : Nat, powK K u k ≠ K.zero
  | 0 => K.zero_ne_one.symm
  | k + 1 => mul_ne_zero K (powK_ne_zero K hu k) hu

theorem powK_inValRing (K : ValuedField) {u : K.F} (hu : inValRing K u) : ∀ k : Nat, inValRing K (powK K u k)
  | 0 => inValRing_one K
  | k + 1 => inValRing_mul K (powK_inValRing K hu k) hu

theorem powK_add (K : ValuedField) (u : K.F) (a b : Nat) :
    powK K u (a + b) = K.mul (powK K u a) (powK K u b) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]
    change powK K u a = K.mul (powK K u a) K.one
    rw [K.mul_comm, K.one_mul]
  | succ k ih =>
    rw [← Nat.add_assoc]
    change K.mul (powK K u (a + k)) u = K.mul (powK K u a) (K.mul (powK K u k) u)
    rw [ih, K.mul_assoc]

theorem discrete_positive_of_u (K : ValuedField) (u : K.F) (hu_ne : u ≠ K.zero) (hu_v : K.v u = some 1) :
    let M := fun w : Vec2 K => InOSpan K [(powK K u 2, K.zero), (K.zero, powK K u 2)] w
    let L := fun (n : Nat) (w : Vec2 K) =>
      InOSpan K [(K.one, K.zero), (K.zero, powK K u (min n 2))] w
    let I := fun w : Vec2 K => ∀ n : Nat, L n w
    IsLattice K M ∧
    (∀ n, IsLattice K (L n)) ∧
    (∀ n w, L (n + 1) w → L n w) ∧
    (∀ w, M w → I w) ∧
    IsBounded K I ∧
    IsFinitelyGeneratedOModule K I ∧
    IsLattice K I := by
  intro M L I
  have hu_ring : inValRing K u := by
    change leVal (some 0) (K.v u)
    rw [hu_v]
    change (0 : Rat) ≤ 1
    decide
  have hdiag_lat : ∀ a b : K.F, a ≠ K.zero → b ≠ K.zero →
      IsLattice K (InOSpan K [(a, K.zero), (K.zero, b)]) := by
    intro a b ha hb
    refine ⟨[(a, K.zero), (K.zero, b)], ?_, fun _ => Iff.rfl⟩
    intro w
    refine ⟨fun i => if i.val = 0 then K.mul w.1 (K.inv a) else K.mul w.2 (K.inv b), ?_⟩
    change w = add2 K (smul2 K (K.mul w.1 (K.inv a)) (a, K.zero))
                      (add2 K (smul2 K (K.mul w.2 (K.inv b)) (K.zero, b)) (K.zero, K.zero))
    ext
    · change w.1 = K.add (K.mul (K.mul w.1 (K.inv a)) a) (K.add (K.mul (K.mul w.2 (K.inv b)) K.zero) K.zero)
      rw [mul_zero, K.add_comm K.zero K.zero, K.zero_add, K.add_comm _ K.zero, K.zero_add,
          K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv_cancel a ha, K.mul_comm w.1 K.one, K.one_mul]
    · change w.2 = K.add (K.mul (K.mul w.1 (K.inv a)) K.zero) (K.add (K.mul (K.mul w.2 (K.inv b)) b) K.zero)
      rw [mul_zero, K.zero_add, K.add_comm _ K.zero, K.zero_add,
          K.mul_assoc, K.mul_comm (K.inv b) b, K.mul_inv_cancel b hb, K.mul_comm w.2 K.one, K.one_mul]
  have hM_lat : IsLattice K M :=
    hdiag_lat (powK K u 2) (powK K u 2) (powK_ne_zero K hu_ne 2) (powK_ne_zero K hu_ne 2)
  have hL_lat : ∀ n, IsLattice K (L n) := fun n =>
    hdiag_lat K.one (powK K u (min n 2)) K.zero_ne_one.symm (powK_ne_zero K hu_ne (min n 2))
  have hstep : ∀ n w, L (n + 1) w → L n w := by
    intro n w hw
    rcases hw with ⟨c, hc, hweq⟩
    if hn : n < 2 then
      have hm1 : min (n + 1) 2 = min n 2 + 1 := by omega
      let c' : Fin 2 → K.F := fun i =>
        if i.val = 0 then c ⟨0, Nat.zero_lt_succ _⟩ else K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) u
      refine ⟨c', fun i => ?_, ?_⟩
      · cases i using Fin.cases with
        | zero => exact hc ⟨0, Nat.zero_lt_succ _⟩
        | succ j => exact inValRing_mul K (hc ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) hu_ring
      · rw [hweq]
        change add2 K (smul2 K (c ⟨0, Nat.zero_lt_succ _⟩) (K.one, K.zero))
                      (add2 K (smul2 K (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (K.zero, powK K u (min (n + 1) 2))) (K.zero, K.zero)) =
               add2 K (smul2 K (c ⟨0, Nat.zero_lt_succ _⟩) (K.one, K.zero))
                      (add2 K (smul2 K (K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) u) (K.zero, powK K u (min n 2))) (K.zero, K.zero))
        congr 2
        ext
        · change K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) K.zero = K.mul (K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) u) K.zero
          rw [mul_zero, mul_zero]
        · change K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (powK K u (min (n + 1) 2)) =
                 K.mul (K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) u) (powK K u (min n 2))
          rw [hm1]
          change K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (K.mul (powK K u (min n 2)) u) =
                 K.mul (K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) u) (powK K u (min n 2))
          rw [K.mul_comm (powK K u (min n 2)) u, K.mul_assoc]
    else
      have hm : min (n + 1) 2 = min n 2 := by omega
      refine ⟨c, hc, ?_⟩
      rw [hweq]
      change add2 K (smul2 K (c ⟨0, Nat.zero_lt_succ _⟩) (K.one, K.zero))
                    (add2 K (smul2 K (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (K.zero, powK K u (min (n + 1) 2))) (K.zero, K.zero)) =
             add2 K (smul2 K (c ⟨0, Nat.zero_lt_succ _⟩) (K.one, K.zero))
                    (add2 K (smul2 K (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (K.zero, powK K u (min n 2))) (K.zero, K.zero))
      rw [hm]
  have hM_sub : ∀ w, M w → I w := by
    intro w hw n
    rcases hw with ⟨c, hc, hweq⟩
    have hmle : min n 2 ≤ 2 := Nat.min_le_right n 2
    let k := 2 - min n 2
    have h2eq : 2 = min n 2 + k := (Nat.add_sub_cancel' hmle).symm
    let c' : Fin 2 → K.F := fun i =>
      if i.val = 0 then K.mul (c ⟨0, Nat.zero_lt_succ _⟩) (powK K u 2)
      else K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (powK K u k)
    refine ⟨c', fun i => ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => exact inValRing_mul K (hc ⟨0, Nat.zero_lt_succ _⟩) (powK_inValRing K hu_ring 2)
      | succ j => exact inValRing_mul K (hc ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (powK_inValRing K hu_ring k)
    · rw [hweq]
      change add2 K (smul2 K (c ⟨0, Nat.zero_lt_succ _⟩) (powK K u 2, K.zero))
                    (add2 K (smul2 K (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (K.zero, powK K u 2)) (K.zero, K.zero)) =
             add2 K (smul2 K (K.mul (c ⟨0, Nat.zero_lt_succ _⟩) (powK K u 2)) (K.one, K.zero))
                    (add2 K (smul2 K (K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (powK K u k)) (K.zero, powK K u (min n 2))) (K.zero, K.zero))
      congr 1
      · ext
        · change K.mul (c ⟨0, Nat.zero_lt_succ _⟩) (powK K u 2) = K.mul (K.mul (c ⟨0, Nat.zero_lt_succ _⟩) (powK K u 2)) K.one
          rw [K.mul_comm _ K.one, K.one_mul]
        · change K.mul (c ⟨0, Nat.zero_lt_succ _⟩) K.zero = K.mul (K.mul (c ⟨0, Nat.zero_lt_succ _⟩) (powK K u 2)) K.zero
          rw [mul_zero, mul_zero]
      · congr 1
        ext
        · change K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) K.zero = K.mul (K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (powK K u k)) K.zero
          rw [mul_zero, mul_zero]
        · change K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (powK K u 2) =
                 K.mul (K.mul (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (powK K u k)) (powK K u (min n 2))
          conv => lhs; rw [h2eq, powK_add K u (min n 2) k, K.mul_comm (powK K u (min n 2)) (powK K u k), ← K.mul_assoc]
  have hI_iff_L2 : ∀ w, I w ↔ L 2 w := by
    intro w
    constructor
    · intro hw; exact hw 2
    · intro hw n
      if hn0 : n = 0 then rw [hn0]; exact hstep 0 w (hstep 1 w hw)
      else if hn1 : n = 1 then rw [hn1]; exact hstep 1 w hw
      else
        have hm : min n 2 = min 2 2 := by omega
        rcases hw with ⟨c, hc, hweq⟩
        refine ⟨c, hc, ?_⟩
        rw [hweq]
        change add2 K (smul2 K (c ⟨0, Nat.zero_lt_succ _⟩) (K.one, K.zero))
                      (add2 K (smul2 K (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (K.zero, powK K u (min 2 2))) (K.zero, K.zero)) =
               add2 K (smul2 K (c ⟨0, Nat.zero_lt_succ _⟩) (K.one, K.zero))
                      (add2 K (smul2 K (c ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) (K.zero, powK K u (min n 2))) (K.zero, K.zero))
        rw [hm]
  have hI_bdd : IsBounded K I := ⟨L 0, hL_lat 0, fun w hw => hw 0⟩
  have hI_fg : IsFinitelyGeneratedOModule K I :=
    ⟨[(K.one, K.zero), (K.zero, powK K u (min 2 2))], hI_iff_L2⟩
  have hI_lat : IsLattice K I := by
    rcases hL_lat 2 with ⟨gens, hsp, hiff⟩
    exact ⟨gens, hsp, fun w => Iff.trans (hI_iff_L2 w) (hiff w)⟩
  exact ⟨hM_lat, hL_lat, hstep, hM_sub, hI_bdd, hI_fg, hI_lat⟩

end ConcreteDiscretePositive

theorem main :
    (∀ (K : ValuedField) (D : CounterexampleData K),
      IsLattice K (baseLattice K D.x) ∧
      (∀ n, IsLattice K (chainLattice K D.x n)) ∧
      (∀ n w, chainLattice K D.x (n + 1) w → chainLattice K D.x n w) ∧
      (∀ w, baseLattice K D.x w → chainIntersection K D.x w) ∧
      IsBounded K (chainIntersection K D.x) ∧
      (∀ w, chainIntersection K D.x w ↔
        ∀ L, IsLattice K L → (∀ u, chainIntersection K D.x u → L u) → L w) ∧
      ¬ IsFinitelyGeneratedOModule K (chainIntersection K D.x) ∧
      ¬ IsLattice K (chainIntersection K D.x)) ∧
    (∃ (K : ValuedField) (D : CounterexampleData K),
      ¬ IsFinitelyGeneratedOModule K (chainIntersection K D.x) ∧
      ¬ IsLattice K (chainIntersection K D.x)) ∧
    (∃ (K : ValuedField) (u : K.F),
      (∀ a, a ≠ K.zero → ∃ k : Int, K.v a = some k) ∧
      u ≠ K.zero ∧ K.v u = some 1 ∧
      let M := fun w : Vec2 K => InOSpan K [(powK K u 2, K.zero), (K.zero, powK K u 2)] w
      let L := fun (n : Nat) (w : Vec2 K) =>
        InOSpan K [(K.one, K.zero), (K.zero, powK K u (min n 2))] w
      let I := fun w : Vec2 K => ∀ n : Nat, L n w
      IsLattice K M ∧
      (∀ n, IsLattice K (L n)) ∧
      (∀ n w, L (n + 1) w → L n w) ∧
      (∀ w, M w → I w) ∧
      IsBounded K I ∧
      IsFinitelyGeneratedOModule K I ∧
      IsLattice K I) := by
  refine ⟨mo_495342_general, ?_, ?_⟩
  · refine ⟨ratPuiseuxField, ratPuiseuxCounterexample, ?_⟩
    have hgen := mo_495342_general ratPuiseuxField ratPuiseuxCounterexample
    exact ⟨hgen.2.2.2.2.2.2.1, hgen.2.2.2.2.2.2.2⟩
  · exact ⟨ratDiscreteField, uDiscrete, ratDiscrete_discrete, uDiscrete_ne_zero, uDiscrete_v,
           discrete_positive_of_u ratDiscreteField uDiscrete uDiscrete_ne_zero uDiscrete_v⟩

end OMA.P_mo_495342

theorem OMA.solution : type_of% @OMA.S_mo_495342.main :=
  OMA.P_mo_495342.main
