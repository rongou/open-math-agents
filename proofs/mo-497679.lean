import OMAStatements.S_mo_497679

namespace OMA.P_mo_497679

open scoped TensorProduct
open OMA.S_mo_497679

/-! ### Section 1: The finite field `F4`, `Z3`, and embedding into `K = AlgebraicClosure (ZMod 2)` -/

inductive F4 : Type
  | zero
  | one
  | w
  | w2
  deriving DecidableEq

namespace F4

def equivFin4 : F4 ≃ Fin 4 where
  toFun
    | zero => 0
    | one => 1
    | w => 2
    | w2 => 3
  invFun
    | ⟨0, _⟩ => zero
    | ⟨1, _⟩ => one
    | ⟨2, _⟩ => w
    | ⟨3, _⟩ => w2
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype F4 := Fintype.ofEquiv (Fin 4) equivFin4.symm

def add : F4 → F4 → F4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | one, w => w2
  | one, w2 => w
  | w, one => w2
  | w, w => zero
  | w, w2 => one
  | w2, one => w
  | w2, w => one
  | w2, w2 => zero

def mul : F4 → F4 → F4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | w, w => w2
  | w, w2 => one
  | w2, w => one
  | w2, w2 => w

instance : Zero F4 := ⟨zero⟩
instance : One F4 := ⟨one⟩
instance : Add F4 := ⟨add⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩

instance : CommRing F4 where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg a b := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

lemma add_self (a : F4) : a + a = 0 := by cases a <;> rfl

lemma sum_univ_eq (f : F4 → F4) :
    ∑ x : F4, f x = f zero + f one + f w + f w2 := by
  rw [Fintype.sum_equiv equivFin4 _ (fun i => f (equivFin4.symm i)) (fun x => by simp)]
  simp [Fin.sum_univ_four, equivFin4, add_assoc]

end F4

inductive Z3 : Type
  | z0
  | z1
  | z2
  deriving DecidableEq

namespace Z3

def equivFin3 : Z3 ≃ Fin 3 where
  toFun
    | z0 => 0
    | z1 => 1
    | z2 => 2
  invFun
    | ⟨0, _⟩ => z0
    | ⟨1, _⟩ => z1
    | ⟨2, _⟩ => z2
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Z3 := Fintype.ofEquiv (Fin 3) equivFin3.symm

def add : Z3 → Z3 → Z3
  | z0, x => x
  | x, z0 => x
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z1 => z0
  | z2, z2 => z1

def neg : Z3 → Z3
  | z0 => z0
  | z1 => z2
  | z2 => z1

instance : Zero Z3 := ⟨z0⟩
instance : Add Z3 := ⟨add⟩
instance : Neg Z3 := ⟨neg⟩
instance : Sub Z3 := ⟨fun a b => add a (neg b)⟩

instance : AddCommGroup Z3 where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg a b := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

def wpow : Z3 → F4
  | z0 => F4.one
  | z1 => F4.w
  | z2 => F4.w2

lemma wpow_zero : wpow 0 = 1 := rfl

lemma wpow_add (r s : Z3) : wpow (r + s) = wpow r * wpow s := by
  cases r <;> cases s <;> rfl

lemma wpow_neg_mul (r : Z3) : wpow (-r) * wpow r = 1 := by
  cases r <;> rfl

lemma wpow_mul_neg (r : Z3) : wpow r * wpow (-r) = 1 := by
  cases r <;> rfl

lemma wpow_ne_zero (r : Z3) : wpow r ≠ 0 := by
  cases r <;> decide

lemma wpow_injective : Function.Injective wpow := by
  intro r s h
  cases r <;> cases s <;> first | rfl | exact absurd h (by decide)

def wpowBool (r : Z3) (b : Bool) : F4 :=
  if b then wpow r else 1

lemma wpowBool_false (r : Z3) : wpowBool r false = 1 := rfl
lemma wpowBool_true (r : Z3) : wpowBool r true = wpow r := rfl

lemma wpowBool_add (r s : Z3) (b : Bool) :
    wpowBool (r + s) b = wpowBool r b * wpowBool s b := by
  cases b <;> simp [wpowBool, wpow_add]

lemma wpowBool_zero (b : Bool) : wpowBool 0 b = 1 := by
  cases b <;> rfl

lemma sum_univ_eq {M : Type*} [AddCommMonoid M] (f : Z3 → M) :
    ∑ r : Z3, f r = f z0 + f z1 + f z2 := by
  rw [Fintype.sum_equiv equivFin3 _ (fun i => f (equivFin3.symm i)) (fun x => by simp)]
  simp [Fin.sum_univ_three, equivFin3, add_assoc]

end Z3

/-- The algebraically closed field of characteristic 2. -/
abbrev K : Type := AlgebraicClosure (ZMod 2)

lemma K_char2 : CharP K 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2

lemma K_add_self (x : K) : x + x = 0 := by
  have h2 : (2 : K) = 0 := by
    have := CharP.cast_eq_zero K 2
    exact @CharP.cast_eq_zero K _ 2 K_char2
  calc
    x + x = (2 : K) * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

lemma K_neg_eq (x : K) : -x = x := by
  have h := K_add_self x
  exact neg_eq_of_add_eq_zero_right h

lemma exists_omega : ∃ ω : K, ω ^ 2 + ω + 1 = 0 := by
  let p : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : p.degree ≠ 0 := by
    have h2 : p.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := Polynomial.natDegree_X_pow 2
      have hlt : (Polynomial.X + 1 : Polynomial K).natDegree < (Polynomial.X ^ 2 : Polynomial K).natDegree := by
        rw [h1]
        calc
          (Polynomial.X + 1 : Polynomial K).natDegree
              ≤ max (Polynomial.X : Polynomial K).natDegree (1 : Polynomial K).natDegree :=
            Polynomial.natDegree_add_le _ _
          _ = 1 := by simp
          _ < 2 := by decide
      have : p = Polynomial.X ^ 2 + (Polynomial.X + 1) := by ring
      rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  rcases IsAlgClosed.exists_root p hdeg with ⟨ω, hω⟩
  refine ⟨ω, ?_⟩
  simpa [p, Polynomial.IsRoot] using hω

noncomputable def omega : K := exists_omega.choose

lemma omega_sq_add : omega ^ 2 + omega + 1 = 0 := exists_omega.choose_spec

lemma omega_sq : omega ^ 2 = omega + 1 := by
  have h := omega_sq_add
  calc
    omega ^ 2 = (omega ^ 2 + omega + 1) + (omega + 1) := by
      have := K_add_self (omega + 1)
      calc
        omega ^ 2 = omega ^ 2 + 0 := (add_zero _).symm
        _ = omega ^ 2 + ((omega + 1) + (omega + 1)) := by rw [this]
        _ = (omega ^ 2 + omega + 1) + (omega + 1) := by ring
    _ = 0 + (omega + 1) := by rw [h]
    _ = omega + 1 := zero_add _

lemma omega_mul_omega_add_one : omega * (omega + 1) = 1 := by
  calc
    omega * (omega + 1) = omega ^ 2 + omega := by ring
    _ = (omega + 1) + omega := by rw [omega_sq]
    _ = (omega + omega) + 1 := by ring
    _ = 0 + 1 := by rw [K_add_self]
    _ = 1 := zero_add 1

lemma omega_add_one_sq : (omega + 1) ^ 2 = omega := by
  calc
    (omega + 1) ^ 2 = omega ^ 2 + (omega + omega) + 1 := by ring
    _ = (omega + 1) + 0 + 1 := by rw [omega_sq, K_add_self]
    _ = omega + (1 + 1) := by ring
    _ = omega + 0 := by rw [K_add_self]
    _ = omega := add_zero _

lemma omega_ne_one : omega ≠ 1 := by
  intro h
  have h1 := omega_sq_add
  rw [h] at h1
  have h2 : (1 : K) ^ 2 + 1 + 1 = 1 := by
    calc
      (1 : K) ^ 2 + 1 + 1 = (1 + 1) + 1 := by ring
      _ = 0 + 1 := by rw [K_add_self]
      _ = 1 := zero_add 1
  rw [h2] at h1
  exact one_ne_zero h1

/-- Ring homomorphism `F4 →+* K`. -/
noncomputable def ι : F4 →+* K where
  toFun
    | F4.zero => 0
    | F4.one => 1
    | F4.w => omega
    | F4.w2 => omega + 1
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b
    · change (0 : K) = 0 * 0; simp
    · change (0 : K) = 0 * 1; simp
    · change (0 : K) = 0 * omega; simp
    · change (0 : K) = 0 * (omega + 1); simp
    · change (0 : K) = 1 * 0; simp
    · change (1 : K) = 1 * 1; simp
    · change omega = 1 * omega; simp
    · change omega + 1 = 1 * (omega + 1); simp
    · change (0 : K) = omega * 0; simp
    · change omega = omega * 1; simp
    · change omega + 1 = omega * omega
      rw [← sq, omega_sq]
    · change (1 : K) = omega * (omega + 1)
      exact omega_mul_omega_add_one.symm
    · change (0 : K) = (omega + 1) * 0; simp
    · change omega + 1 = (omega + 1) * 1; simp
    · change (1 : K) = (omega + 1) * omega
      rw [mul_comm]; exact omega_mul_omega_add_one.symm
    · change omega = (omega + 1) * (omega + 1)
      rw [← sq, omega_add_one_sq]
  map_zero' := rfl
  map_add' a b := by
    cases a <;> cases b
    · change (0 : K) = 0 + 0; simp
    · change (1 : K) = 0 + 1; simp
    · change omega = 0 + omega; simp
    · change omega + 1 = 0 + (omega + 1); simp
    · change (1 : K) = 1 + 0; simp
    · change (0 : K) = 1 + 1; exact (K_add_self 1).symm
    · change omega + 1 = 1 + omega; ring
    · change omega = 1 + (omega + 1)
      calc
        omega = 0 + omega := (zero_add _).symm
        _ = (1 + 1) + omega := by rw [K_add_self]
        _ = 1 + (omega + 1) := by ring
    · change omega = omega + 0; simp
    · change omega + 1 = omega + 1; rfl
    · change (0 : K) = omega + omega; exact (K_add_self omega).symm
    · change (1 : K) = omega + (omega + 1)
      calc
        (1 : K) = 0 + 1 := (zero_add 1).symm
        _ = (omega + omega) + 1 := by rw [K_add_self]
        _ = omega + (omega + 1) := by ring
    · change omega + 1 = (omega + 1) + 0; simp
    · change omega = (omega + 1) + 1
      calc
        omega = omega + 0 := (add_zero _).symm
        _ = omega + (1 + 1) := by rw [K_add_self]
        _ = (omega + 1) + 1 := by ring
    · change (1 : K) = (omega + 1) + omega
      calc
        (1 : K) = 0 + 1 := (zero_add 1).symm
        _ = (omega + omega) + 1 := by rw [K_add_self]
        _ = (omega + 1) + omega := by ring
    · change (0 : K) = (omega + 1) + (omega + 1); exact (K_add_self (omega + 1)).symm

lemma ι_injective : Function.Injective ι := by
  intro a b h
  have hab : ι (a + b) = 0 := by rw [map_add, h, K_add_self]
  cases c : a + b with
  | zero =>
    have : a = b := by
      cases a <;> cases b <;> first | rfl | (exfalso; revert c; decide)
    exact this
  | one =>
    rw [c] at hab
    exact absurd hab one_ne_zero
  | w =>
    rw [c] at hab
    have : omega = 0 := hab
    have h1 := omega_sq_add
    rw [this] at h1
    simp at h1
  | w2 =>
    rw [c] at hab
    have h1 : omega + 1 = 0 := hab
    have h2 : omega = 1 := by
      calc
        omega = (omega + 1) + 1 := by
          rw [add_assoc, K_add_self, add_zero]
        _ = 0 + 1 := by rw [h1]
        _ = 1 := zero_add 1
    exact absurd h2 omega_ne_one

lemma ι_ne_zero {a : F4} (ha : a ≠ 0) : ι a ≠ 0 := fun h =>
  ha (ι_injective (h.trans (map_zero ι).symm))

/-! ### Section 2: Basis index `Idx` and the 48-dimensional cocommutative Hopf algebra `H` -/

/-- Basis index `(a, b, lam, r)` corresponding to `x^a y^b e_lam g^r`. -/
structure Idx : Type where
  a : Bool
  b : Bool
  lam : F4
  r : Z3
  deriving DecidableEq

instance : Fintype Idx :=
  Fintype.ofEquiv (Bool × Bool × F4 × Z3)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun i => (i.a, i.b, i.lam, i.r)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma sum_idx {M : Type*} [AddCommMonoid M] (f : Idx → M) :
    ∑ i : Idx, f i = ∑ a : Bool, ∑ b : Bool, ∑ lam : F4, ∑ r : Z3, f ⟨a, b, lam, r⟩ := by
  let e : Idx ≃ Bool × Bool × F4 × Z3 :=
    { toFun := fun i => (i.a, i.b, i.lam, i.r)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e f (fun p => f ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩) (fun i => by cases i; rfl)]
  simp [Fintype.sum_prod_type]

/-- Multiplication table of `A_lam = K⟨x, y⟩ / (x^2 = 0, y^2 = 0, xy + yx = lam)`
on basis `(false, false) = 1, (true, false) = x, (false, true) = y, (true, true) = xy`. -/
def mulXY (a1 b1 a2 b2 : Bool) (lam : F4) (a b : Bool) : F4 :=
  match a1, b1, a2, b2, a, b with
  | false, false, a2, b2, a, b => if a = a2 ∧ b = b2 then 1 else 0
  | a1, b1, false, false, a, b => if a = a1 ∧ b = b1 then 1 else 0
  | true, false, false, true, true, true => 1
  | false, true, true, false, true, true => 1
  | false, true, true, false, false, false => lam
  | false, true, true, true, false, true => lam
  | true, true, true, false, true, false => lam
  | true, true, true, true, true, true => lam
  | _, _, _, _, _, _ => 0

lemma mulXY_right_one (a1 b1 a b : Bool) (lam : F4) :
    mulXY a1 b1 false false lam a b = if a = a1 ∧ b = b1 then 1 else 0 := by
  cases a1 <;> cases b1 <;> rfl

lemma mulXY_homog (a1 b1 a2 b2 a b : Bool) (lam : F4) (r : Z3) :
    Z3.wpowBool r a * mulXY a1 b1 a2 b2 (Z3.wpow r * lam) a b =
      Z3.wpowBool r a1 * Z3.wpowBool r a2 * mulXY a1 b1 a2 b2 lam a b := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a <;> cases b <;>
    simp [mulXY, Z3.wpowBool, mul_comm, mul_left_comm]

lemma mulXY_assoc (a1 b1 a2 b2 a3 b3 a b : Bool) (lam : F4) :
    (∑ ma : Bool, ∑ mb : Bool, mulXY a1 b1 a2 b2 lam ma mb * mulXY ma mb a3 b3 lam a b) =
    (∑ ma : Bool, ∑ mb : Bool, mulXY a2 b2 a3 b3 lam ma mb * mulXY a1 b1 ma mb lam a b) := by
  simp only [Fintype.sum_bool]
  revert a1 b1 a2 b2 a3 b3 a b lam
  decide

/-- Structure constants for multiplication of basis elements in `H`. -/
def mulCoeff (u v w : Idx) : F4 :=
  if w.lam = u.lam ∧ v.lam = Z3.wpow u.r * u.lam ∧ w.r = u.r + v.r then
    Z3.wpowBool u.r v.a * mulXY u.a u.b v.a v.b u.lam w.a w.b
  else 0

lemma mulCoeff_assoc (u v w t : Idx) :
    (∑ m : Idx, mulCoeff u v m * mulCoeff m w t) =
    (∑ m : Idx, mulCoeff v w m * mulCoeff u m t) := by
  have hlhs :
      (∑ m : Idx, mulCoeff u v m * mulCoeff m w t) =
      if t.lam = u.lam ∧ v.lam = Z3.wpow u.r * u.lam ∧
          w.lam = Z3.wpow v.r * v.lam ∧ t.r = u.r + v.r + w.r then
        Z3.wpowBool u.r v.a * Z3.wpowBool (u.r + v.r) w.a *
          ∑ ma : Bool, ∑ mb : Bool,
            mulXY u.a u.b v.a v.b u.lam ma mb * mulXY ma mb w.a w.b u.lam t.a t.b
      else 0 := by
    by_cases hcond : t.lam = u.lam ∧ v.lam = Z3.wpow u.r * u.lam ∧
        w.lam = Z3.wpow v.r * v.lam ∧ t.r = u.r + v.r + w.r
    · rw [if_pos hcond]
      rcases hcond with ⟨htl, hvl, hwl, htr⟩
      have heq :
          (∑ m : Idx, mulCoeff u v m * mulCoeff m w t) =
          ∑ ma : Bool, ∑ mb : Bool,
            mulCoeff u v ⟨ma, mb, u.lam, u.r + v.r⟩ *
              mulCoeff ⟨ma, mb, u.lam, u.r + v.r⟩ w t := by
        rw [sum_idx]
        refine Finset.sum_congr rfl fun ma _ => Finset.sum_congr rfl fun mb _ => ?_
        rw [Finset.sum_eq_single u.lam]
        · rw [Finset.sum_eq_single (u.r + v.r)]
          · intro mr _ hmr
            simp [mulCoeff, hmr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro ml _ hml
          refine Finset.sum_eq_zero fun mr _ => ?_
          simp [mulCoeff, hml]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq]
      have hwl' : w.lam = Z3.wpow (u.r + v.r) * u.lam := by
        rw [hwl, hvl, Z3.wpow_add]; ring
      simp only [mulCoeff, htl, hvl, hwl', htr, and_self, ite_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ma _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mb _ => ?_
      ring
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun m _ => ?_
      unfold mulCoeff
      split_ifs with h1 h2
      · exfalso
        apply hcond
        refine ⟨h2.1.trans h1.1, h1.2.1, ?_, ?_⟩
        · rw [h2.2.1, h1.1, h1.2.2, Z3.wpow_add, h1.2.1]; ring
        · rw [h2.2.2, h1.2.2]
      · simp
      · simp
      · simp
  have hrhs :
      (∑ m : Idx, mulCoeff v w m * mulCoeff u m t) =
      if t.lam = u.lam ∧ v.lam = Z3.wpow u.r * u.lam ∧
          w.lam = Z3.wpow v.r * v.lam ∧ t.r = u.r + v.r + w.r then
        Z3.wpowBool u.r v.a * Z3.wpowBool (u.r + v.r) w.a *
          ∑ ma : Bool, ∑ mb : Bool,
            mulXY v.a v.b w.a w.b u.lam ma mb * mulXY u.a u.b ma mb u.lam t.a t.b
      else 0 := by
    by_cases hcond : t.lam = u.lam ∧ v.lam = Z3.wpow u.r * u.lam ∧
        w.lam = Z3.wpow v.r * v.lam ∧ t.r = u.r + v.r + w.r
    · rw [if_pos hcond]
      rcases hcond with ⟨htl, hvl, hwl, htr⟩
      have heq :
          (∑ m : Idx, mulCoeff v w m * mulCoeff u m t) =
          ∑ ma : Bool, ∑ mb : Bool,
            mulCoeff v w ⟨ma, mb, v.lam, v.r + w.r⟩ *
              mulCoeff u ⟨ma, mb, v.lam, v.r + w.r⟩ t := by
        rw [sum_idx]
        refine Finset.sum_congr rfl fun ma _ => Finset.sum_congr rfl fun mb _ => ?_
        rw [Finset.sum_eq_single v.lam]
        · rw [Finset.sum_eq_single (v.r + w.r)]
          · intro mr _ hmr
            simp [mulCoeff, hmr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro ml _ hml
          refine Finset.sum_eq_zero fun mr _ => ?_
          simp [mulCoeff, hml]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq]
      have htr' : t.r = u.r + (v.r + w.r) := by rw [htr, add_assoc]
      simp only [mulCoeff, htl, hvl, hwl, htr', and_self, ite_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ma _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mb _ => ?_
      have hhom := mulXY_homog v.a v.b w.a w.b ma mb u.lam u.r
      rw [Z3.wpowBool_add]
      calc
        Z3.wpowBool v.r w.a * mulXY v.a v.b w.a w.b (Z3.wpow u.r * u.lam) ma mb *
            (Z3.wpowBool u.r ma * mulXY u.a u.b ma mb u.lam t.a t.b)
          = Z3.wpowBool v.r w.a *
              (Z3.wpowBool u.r ma * mulXY v.a v.b w.a w.b (Z3.wpow u.r * u.lam) ma mb) *
              mulXY u.a u.b ma mb u.lam t.a t.b := by ring
        _ = Z3.wpowBool v.r w.a *
              (Z3.wpowBool u.r v.a * Z3.wpowBool u.r w.a * mulXY v.a v.b w.a w.b u.lam ma mb) *
              mulXY u.a u.b ma mb u.lam t.a t.b := by rw [hhom]
        _ = Z3.wpowBool u.r v.a * (Z3.wpowBool u.r w.a * Z3.wpowBool v.r w.a) *
              (mulXY v.a v.b w.a w.b u.lam ma mb * mulXY u.a u.b ma mb u.lam t.a t.b) := by ring
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun m _ => ?_
      unfold mulCoeff
      split_ifs with h1 h2
      · exfalso
        apply hcond
        refine ⟨h2.1, ?_, h1.2.1, ?_⟩
        · rw [← h1.1, h2.2.1]
        · rw [h2.2.2, h1.2.2, add_assoc]
      · simp
      · simp
      · simp
  rw [hlhs, hrhs]
  split_ifs
  · rw [mulXY_assoc]
  · rfl

/-- Underlying type of the 48-dimensional Hopf algebra `H`. -/
def H : Type := Idx → K

noncomputable instance instAddCommGroupH : AddCommGroup H := Pi.addCommGroup

lemma H_ext {x y : H} (h : ∀ i : Idx, x i = y i) : x = y := funext h

@[simp] lemma H_zero_apply (i : Idx) : (0 : H) i = 0 := rfl
@[simp] lemma H_add_apply (x y : H) (i : Idx) : (x + y) i = x i + y i := rfl

lemma H_sum_apply {α : Type*} (s : Finset α) (f : α → H) (i : Idx) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i :=
  Finset.sum_apply i s f

/-- Standard basis vector `b i` of `H`. -/
noncomputable def bH (i : Idx) : H := Pi.single i 1

@[simp] lemma bH_apply (u v : Idx) : bH u v = if v = u then 1 else 0 :=
  Pi.single_apply u (1 : K) v

/-- Multiplication on `H`. -/
noncomputable def mulH (x y : H) : H :=
  fun w => ∑ u : Idx, ∑ v : Idx, x u * y v * ι (mulCoeff u v w)

/-- Unit element `1 = ∑ lam, b (false, false, lam, 0)` of `H`. -/
noncomputable def oneH : H :=
  fun i => if i.a = false ∧ i.b = false ∧ i.r = 0 then 1 else 0

lemma mulH_bH (u v : Idx) :
    mulH (bH u) (bH v) = fun w => ι (mulCoeff u v w) := by
  apply H_ext; intro w
  unfold mulH bH
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hv'; simp [hv']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u' _ hu'
    refine Finset.sum_eq_zero fun v' _ => ?_
    simp [hu']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mulH_assoc (x y z : H) : mulH (mulH x y) z = mulH x (mulH y z) := by
  apply H_ext; intro t
  unfold mulH
  have h1 :
      (∑ m : Idx, ∑ v : Idx, (∑ u : Idx, ∑ v' : Idx, x u * y v' * ι (mulCoeff u v' m)) *
        z v * ι (mulCoeff m v t)) =
      ∑ u : Idx, ∑ v' : Idx, ∑ v : Idx,
        x u * y v' * z v * ι (∑ m : Idx, mulCoeff u v' m * mulCoeff m v t) := by
    simp_rw [Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ v : Idx, ∑ m : Idx, ∑ u : Idx, ∑ v' : Idx,
          x u * y v' * ι (mulCoeff u v' m) * z v * ι (mulCoeff m v t)
        = ∑ v : Idx, ∑ u : Idx, ∑ m : Idx, ∑ v' : Idx,
          x u * y v' * ι (mulCoeff u v' m) * z v * ι (mulCoeff m v t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u : Idx, ∑ v : Idx, ∑ m : Idx, ∑ v' : Idx,
          x u * y v' * ι (mulCoeff u v' m) * z v * ι (mulCoeff m v t) := Finset.sum_comm
      _ = ∑ u : Idx, ∑ v : Idx, ∑ v' : Idx, ∑ m : Idx,
          x u * y v' * ι (mulCoeff u v' m) * z v * ι (mulCoeff m v t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u : Idx, ∑ v' : Idx, ∑ v : Idx, ∑ m : Idx,
          x u * y v' * z v * (ι (mulCoeff u v' m) * ι (mulCoeff m v t)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun v _ =>
            Finset.sum_congr rfl fun m _ => by ring
  have h2 :
      (∑ u : Idx, ∑ m : Idx, x u * (∑ v' : Idx, ∑ v : Idx, y v' * z v * ι (mulCoeff v' v m)) *
        ι (mulCoeff u m t)) =
      ∑ u : Idx, ∑ v' : Idx, ∑ v : Idx,
        x u * y v' * z v * ι (∑ m : Idx, mulCoeff v' v m * mulCoeff u m t) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc
      ∑ m : Idx, ∑ v' : Idx, ∑ v : Idx,
          x u * (y v' * z v * ι (mulCoeff v' v m)) * ι (mulCoeff u m t)
        = ∑ v' : Idx, ∑ m : Idx, ∑ v : Idx,
          x u * (y v' * z v * ι (mulCoeff v' v m)) * ι (mulCoeff u m t) := Finset.sum_comm
      _ = ∑ v' : Idx, ∑ v : Idx, ∑ m : Idx,
          x u * y v' * z v * (ι (mulCoeff v' v m) * ι (mulCoeff u m t)) := by
          refine Finset.sum_congr rfl fun v' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun m _ => by ring
  rw [h1, h2]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v' _ =>
    Finset.sum_congr rfl fun v _ => by rw [mulCoeff_assoc]

lemma oneH_mulH (x : H) : mulH oneH x = x := by
  apply H_ext; intro w
  unfold mulH oneH
  have hsum :
      (∑ u : Idx, ∑ v : Idx, (if u.a = false ∧ u.b = false ∧ u.r = 0 then (1 : K) else 0) *
        x v * ι (mulCoeff u v w)) =
      ∑ v : Idx, x v * ι (mulCoeff ⟨false, false, w.lam, 0⟩ v w) := by
    rw [Finset.sum_eq_single ⟨false, false, w.lam, 0⟩]
    · simp
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases h1 : u.a = false ∧ u.b = false ∧ u.r = 0
      · have hlam : u.lam ≠ w.lam := by
          intro heq
          apply hu
          cases u
          simp only at h1 heq
          rcases h1 with ⟨rfl, rfl, rfl⟩
          subst heq; rfl
        have hmc : mulCoeff u v w = 0 := by simp [mulCoeff, hlam.symm]
        simp [hmc]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  rw [Finset.sum_eq_single w]
  · simp [mulCoeff, Z3.wpow_zero, Z3.wpowBool_zero, mulXY]
  · intro v _ hv
    have hmc : mulCoeff ⟨false, false, w.lam, 0⟩ v w = 0 := by
      unfold mulCoeff
      simp only [Z3.wpow_zero, one_mul, zero_add, Z3.wpowBool_zero, mulXY]
      split_ifs with h1 h2
      · exfalso
        apply hv
        cases v; cases w
        simp only at h1 h2
        rcases h1 with ⟨_, hlam, hr⟩
        rcases h2 with ⟨ha, hb⟩
        subst ha; subst hb; subst hlam; subst hr; rfl
      · rfl
      · rfl
    simp [hmc]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mulH_oneH (x : H) : mulH x oneH = x := by
  apply H_ext; intro w
  unfold mulH oneH
  rw [Finset.sum_eq_single w]
  · rw [Finset.sum_eq_single ⟨false, false, Z3.wpow w.r * w.lam, 0⟩]
    · simp [mulCoeff, Z3.wpowBool_false, mulXY_right_one]
    · intro v _ hv
      by_cases h1 : v.a = false ∧ v.b = false ∧ v.r = 0
      · have hlam : v.lam ≠ Z3.wpow w.r * w.lam := by
          intro heq
          apply hv
          cases v
          simp only at h1 heq
          rcases h1 with ⟨rfl, rfl, rfl⟩
          subst heq; rfl
        have hmc : mulCoeff w v w = 0 := by simp [mulCoeff, hlam]
        simp [hmc]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases h1 : v.a = false ∧ v.b = false ∧ v.r = 0
    · have hmc : mulCoeff u v w = 0 := by
        unfold mulCoeff
        split_ifs with h2
        · rcases h1 with ⟨hva, hvb, hvr⟩
          rw [hva, hvb, Z3.wpowBool_false, one_mul, mulXY_right_one]
          rw [if_neg]
          intro h3
          apply hu
          cases u; cases w
          simp only at h2 h3 hvr
          rcases h2 with ⟨hl, _, hr⟩
          rw [hvr, add_zero] at hr
          rcases h3 with ⟨ha, hb⟩
          subst ha; subst hb; subst hl; subst hr; rfl
        · rfl
      simp [hmc]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable instance instRingH : Ring H where
  mul := mulH
  one := oneH
  mul_assoc := mulH_assoc
  one_mul := oneH_mulH
  mul_one := mulH_oneH
  left_distrib a b c := by
    apply H_ext; intro w; change mulH a (b + c) w = mulH a b w + mulH a c w
    unfold mulH
    simp only [H_add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  right_distrib a b c := by
    apply H_ext; intro w; change mulH (a + b) c w = mulH a c w + mulH b c w
    unfold mulH
    simp only [H_add_apply, add_mul, Finset.sum_add_distrib]
  zero_mul a := by
    apply H_ext; intro w; change mulH 0 a w = 0
    simp [mulH]
  mul_zero a := by
    apply H_ext; intro w; change mulH a 0 w = 0
    simp [mulH]

private lemma mulH_smul_left (c : K) (x y : H) (w : Idx) :
    mulH (fun u => c * x u) y w = c * mulH x y w := by
  simp only [mulH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

private lemma mulH_smul_right (c : K) (x y : H) (w : Idx) :
    mulH x (fun v => c * y v) w = c * mulH x y w := by
  simp only [mulH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

noncomputable instance instAlgebraKH : Algebra K H where
  algebraMap :=
    { toFun := fun c => fun i => c * oneH i
      map_one' := by apply H_ext; intro i; change 1 * oneH i = oneH i; exact one_mul _
      map_mul' := fun c d => by
        apply H_ext; intro i
        change (c * d) * oneH i = mulH (fun u => c * oneH u) (fun v => d * oneH v) i
        rw [mulH_smul_left c oneH (fun v => d * oneH v) i, mulH_smul_right d oneH oneH i,
          oneH_mulH, mul_assoc]
      map_zero' := by apply H_ext; intro i; change 0 * oneH i = 0; exact zero_mul _
      map_add' := fun c d => by
        apply H_ext; intro i; change (c + d) * oneH i = c * oneH i + d * oneH i; exact add_mul _ _ _ }
  smul := fun c x i => c * x i
  commutes' := fun c x => by
    apply H_ext; intro i
    change mulH (fun u => c * oneH u) x i = mulH x (fun v => c * oneH v) i
    rw [mulH_smul_left c oneH x i, mulH_smul_right c x oneH i, oneH_mulH, mulH_oneH]
  smul_def' := fun c x => by
    apply H_ext; intro i
    change c * x i = mulH (fun u => c * oneH u) x i
    rw [mulH_smul_left c oneH x i, oneH_mulH]

@[simp] lemma H_smul_apply (c : K) (x : H) (i : Idx) : (c • x) i = c * x i := rfl

noncomputable instance instFiniteDimensionalKH : FiniteDimensional K H :=
  Module.Finite.equiv
    ({ toFun := id
       invFun := id
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (Idx → K) ≃ₗ[K] H)

lemma eq_sum_bH (x : H) : x = ∑ i : Idx, x i • bH i := by
  apply H_ext; intro j
  rw [H_sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma bH_mul (u v : Idx) : bH u * bH v = ∑ w : Idx, ι (mulCoeff u v w) • bH w := by
  change mulH (bH u) (bH v) = _
  rw [mulH_bH]
  apply H_ext; intro w
  rw [H_sum_apply, Finset.sum_eq_single w]
  · simp
  · intro w' _ hw'; simp [Ne.symm hw']
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### Section 3: Coalgebra, Cocommutative Bialgebra, and Hopf Algebra structure on `H` -/

/-- Whether a bit `a` splits disjointly into `(a1, a2)`. -/
def bitSplit (a a1 a2 : Bool) : Prop :=
  match a with
  | false => a1 = false ∧ a2 = false
  | true => (a1 = true ∧ a2 = false) ∨ (a1 = false ∧ a2 = true)

instance (a a1 a2 : Bool) : Decidable (bitSplit a a1 a2) := by
  cases a <;> unfold bitSplit <;> infer_instance

/-- Comultiplication coefficient: `1` if `u` splits into `(v, w)`, else `0`. -/
def comulCond (u v w : Idx) : Prop :=
  bitSplit u.a v.a w.a ∧ bitSplit u.b v.b w.b ∧ v.lam + w.lam = u.lam ∧ v.r = u.r ∧ w.r = u.r

instance (u v w : Idx) : Decidable (comulCond u v w) := by
  unfold comulCond; infer_instance

/-- Counit linear map `H →ₗ[K] K`. -/
noncomputable def counitH : H →ₗ[K] K where
  toFun x := ∑ r : Z3, x ⟨false, false, 0, r⟩
  map_add' x y := by simp only [H_add_apply, Finset.sum_add_distrib]
  map_smul' c x := by simp only [H_smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

lemma counitH_bH (u : Idx) :
    counitH (bH u) = if u.a = false ∧ u.b = false ∧ u.lam = 0 then 1 else 0 := by
  unfold counitH bH
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : u.a = false ∧ u.b = false ∧ u.lam = 0
  · rw [if_pos h]
    rw [Finset.sum_eq_single u.r]
    · have hu : (⟨false, false, 0, u.r⟩ : Idx) = u := by
        cases u; simp only at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      rw [hu]; simp
    · intro r _ hr
      have hne : (⟨false, false, 0, r⟩ : Idx) ≠ u := fun heq => hr (congrArg Idx.r heq)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : (⟨false, false, 0, r⟩ : Idx) ≠ u := by
      intro heq; apply h; rw [← heq]; exact ⟨rfl, rfl, rfl⟩
    simp [hne]

/-- Comultiplication linear map `H →ₗ[K] H ⊗[K] H`. -/
noncomputable def comulHRaw : H →ₗ[K] H ⊗[K] H where
  toFun x := ∑ u : Idx, x u • ∑ v : Idx, ∑ w : Idx,
    if comulCond u v w then bH v ⊗ₜ[K] bH w else 0
  map_add' x y := by
    change (∑ u : Idx, (x u + y u) • _) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ u : Idx, (c * x u) • _) = _
    simp only [mul_smul, RingHom.id_apply, Finset.smul_sum]

noncomputable def comulH : H →ₗ[K] H ⊗[K] H :=
  Classical.choose (⟨comulHRaw, rfl⟩ : ∃ f : H →ₗ[K] H ⊗[K] H, f = comulHRaw)

lemma comulH_eq : comulH = comulHRaw :=
  Classical.choose_spec (⟨comulHRaw, rfl⟩ : ∃ f : H →ₗ[K] H ⊗[K] H, f = comulHRaw)

lemma comulH_bH (u : Idx) :
    comulH (bH u) = ∑ v : Idx, ∑ w : Idx, if comulCond u v w then bH v ⊗ₜ[K] bH w else 0 := by
  rw [comulH_eq]
  change (∑ u' : Idx, (Pi.single u (1 : K) : Idx → K) u' •
    ∑ v : Idx, ∑ w : Idx, if comulCond u' v w then bH v ⊗ₜ[K] bH w else 0) = _
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hu'; simp [hu']
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma linearMap_ext_bH {M : Type*} [AddCommMonoid M] [Module K M] {f g : H →ₗ[K] M}
    (h : ∀ u : Idx, f (bH u) = g (bH u)) : f = g := by
  apply LinearMap.ext
  intro x
  rw [eq_sum_bH x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => by simp [h u]

lemma bitSplit_comm (a a1 a2 : Bool) : bitSplit a a1 a2 ↔ bitSplit a a2 a1 := by
  cases a <;> cases a1 <;> cases a2 <;> decide

lemma comulCond_comm (u v w : Idx) : comulCond u v w ↔ comulCond u w v := by
  simp only [comulCond, bitSplit_comm, add_comm v.lam w.lam]
  tauto

lemma bitSplit_assoc_iff (a a1 a2 a3 : Bool) :
    (∃ m : Bool, bitSplit a m a3 ∧ bitSplit m a1 a2) ↔
    (∃ m : Bool, bitSplit a a1 m ∧ bitSplit m a2 a3) := by
  cases a <;> cases a1 <;> cases a2 <;> cases a3 <;> decide

lemma bitSplit_unique_mid_left (a a1 a2 a3 m1 m2 : Bool)
    (h1 : bitSplit a m1 a3 ∧ bitSplit m1 a1 a2)
    (h2 : bitSplit a m2 a3 ∧ bitSplit m2 a1 a2) : m1 = m2 := by
  cases a <;> cases a1 <;> cases a2 <;> cases a3 <;> cases m1 <;> cases m2 <;>
    first | rfl | (exfalso; revert h1 h2; decide)

lemma bitSplit_unique_mid_right (a a1 a2 a3 m1 m2 : Bool)
    (h1 : bitSplit a a1 m1 ∧ bitSplit m1 a2 a3)
    (h2 : bitSplit a a1 m2 ∧ bitSplit m2 a2 a3) : m1 = m2 := by
  cases a <;> cases a1 <;> cases a2 <;> cases a3 <;> cases m1 <;> cases m2 <;>
    first | rfl | (exfalso; revert h1 h2; decide)

lemma comulH_coassoc :
    TensorProduct.assoc K H H H ∘ₗ comulH.rTensor H ∘ₗ comulH =
      comulH.lTensor H ∘ₗ comulH := by
  apply linearMap_ext_bH
  intro u
  simp only [LinearMap.comp_apply, comulH_bH, map_sum, LinearEquiv.coe_coe]
  have hL :
      (∑ x : Idx, ∑ y : Idx,
        (TensorProduct.assoc K H H H)
          ((comulH.rTensor H) (if comulCond u x y then bH x ⊗ₜ[K] bH y else 0))) =
      ∑ v1 : Idx, ∑ v2 : Idx, ∑ v3 : Idx,
        (if (∃ m : Idx, comulCond u m v3 ∧ comulCond m v1 v2) then
          bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0) := by
    have hstep :
        (∑ m : Idx, ∑ v3 : Idx,
          (TensorProduct.assoc K H H H)
            ((comulH.rTensor H) (if comulCond u m v3 then bH m ⊗ₜ[K] bH v3 else 0))) =
        ∑ m : Idx, ∑ v3 : Idx, ∑ v1 : Idx, ∑ v2 : Idx,
          if comulCond u m v3 ∧ comulCond m v1 v2 then
            bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0 := by
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun v3 _ => ?_
      split_ifs with h1
      · simp only [LinearMap.rTensor_tmul, comulH_bH, TensorProduct.sum_tmul, map_sum,
          h1, true_and]
        refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ => ?_
        split_ifs <;> simp
      · simp [h1]
    rw [hstep]
    -- reorder sums: m, v3, v1, v2 -> v1, v2, v3, m
    calc
      ∑ m : Idx, ∑ v3 : Idx, ∑ v1 : Idx, ∑ v2 : Idx,
          (if comulCond u m v3 ∧ comulCond m v1 v2 then bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0)
        = ∑ v1 : Idx, ∑ v2 : Idx, ∑ v3 : Idx, ∑ m : Idx,
          (if comulCond u m v3 ∧ comulCond m v1 v2 then bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0) := by
          rw [Finset.sum_comm]
          trans (∑ v3 : Idx, ∑ v1 : Idx, ∑ m : Idx, ∑ v2 : Idx,
            (if comulCond u m v3 ∧ comulCond m v1 v2 then bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0))
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v1 _ => ?_
          trans (∑ v3 : Idx, ∑ v2 : Idx, ∑ m : Idx,
            (if comulCond u m v3 ∧ comulCond m v1 v2 then bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0))
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          exact Finset.sum_comm
      _ = ∑ v1 : Idx, ∑ v2 : Idx, ∑ v3 : Idx,
          (if (∃ m : Idx, comulCond u m v3 ∧ comulCond m v1 v2) then
            bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0) := by
          refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ =>
            Finset.sum_congr rfl fun v3 _ => ?_
          by_cases hex : ∃ m : Idx, comulCond u m v3 ∧ comulCond m v1 v2
          · rw [if_pos hex]
            rcases hex with ⟨m0, hm0⟩
            rw [Finset.sum_eq_single m0]
            · simp [hm0]
            · intro m _ hm
              rw [if_neg]
              intro hm'
              apply hm
              cases m; cases m0
              have ha := bitSplit_unique_mid_left u.a v1.a v2.a v3.a _ _ ⟨hm'.1.1, hm'.2.1⟩ ⟨hm0.1.1, hm0.2.1⟩
              have hb := bitSplit_unique_mid_left u.b v1.b v2.b v3.b _ _ ⟨hm'.1.2.1, hm'.2.2.1⟩ ⟨hm0.1.2.1, hm0.2.2.1⟩
              have hlam : _ = _ := hm'.2.2.2.1.symm.trans hm0.2.2.2.1
              have hr : _ = _ := hm'.1.2.2.2.1.trans hm0.1.2.2.2.1.symm
              simp only at ha hb hlam hr
              subst ha; subst hb; subst hlam; subst hr; rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hex]
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [if_neg fun h => hex ⟨m, h⟩]
  have hR :
      (∑ x : Idx, ∑ y : Idx,
        (comulH.lTensor H) (if comulCond u x y then bH x ⊗ₜ[K] bH y else 0)) =
      ∑ v1 : Idx, ∑ v2 : Idx, ∑ v3 : Idx,
        (if (∃ m : Idx, comulCond u v1 m ∧ comulCond m v2 v3) then
          bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0) := by
    have hstep :
        (∑ v1 : Idx, ∑ m : Idx,
          (comulH.lTensor H) (if comulCond u v1 m then bH v1 ⊗ₜ[K] bH m else 0)) =
        ∑ v1 : Idx, ∑ m : Idx, ∑ v2 : Idx, ∑ v3 : Idx,
          if comulCond u v1 m ∧ comulCond m v2 v3 then
            bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0 := by
      refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun m _ => ?_
      split_ifs with h1
      · simp only [LinearMap.lTensor_tmul, comulH_bH, TensorProduct.tmul_sum, h1, true_and]
        refine Finset.sum_congr rfl fun v2 _ => Finset.sum_congr rfl fun v3 _ => ?_
        split_ifs <;> simp
      · simp [h1]
    rw [hstep]
    refine Finset.sum_congr rfl fun v1 _ => ?_
    calc
      ∑ m : Idx, ∑ v2 : Idx, ∑ v3 : Idx,
          (if comulCond u v1 m ∧ comulCond m v2 v3 then bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0)
        = ∑ v2 : Idx, ∑ v3 : Idx, ∑ m : Idx,
          (if comulCond u v1 m ∧ comulCond m v2 v3 then bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ v2 : Idx, ∑ v3 : Idx,
          (if (∃ m : Idx, comulCond u v1 m ∧ comulCond m v2 v3) then
            bH v1 ⊗ₜ[K] (bH v2 ⊗ₜ[K] bH v3) else 0) := by
          refine Finset.sum_congr rfl fun v2 _ => Finset.sum_congr rfl fun v3 _ => ?_
          by_cases hex : ∃ m : Idx, comulCond u v1 m ∧ comulCond m v2 v3
          · rw [if_pos hex]
            rcases hex with ⟨m0, hm0⟩
            rw [Finset.sum_eq_single m0]
            · simp [hm0]
            · intro m _ hm
              rw [if_neg]
              intro hm'
              apply hm
              cases m; cases m0
              have ha := bitSplit_unique_mid_right u.a v1.a v2.a v3.a _ _ ⟨hm'.1.1, hm'.2.1⟩ ⟨hm0.1.1, hm0.2.1⟩
              have hb := bitSplit_unique_mid_right u.b v1.b v2.b v3.b _ _ ⟨hm'.1.2.1, hm'.2.2.1⟩ ⟨hm0.1.2.1, hm0.2.2.1⟩
              have hlam : _ = _ := hm'.2.2.2.1.symm.trans hm0.2.2.2.1
              have hr : _ = _ := hm'.1.2.2.2.2.trans hm0.1.2.2.2.2.symm
              simp only at ha hb hlam hr
              subst ha; subst hb; subst hlam; subst hr; rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hex]
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [if_neg fun h => hex ⟨m, h⟩]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun v1 _ => Finset.sum_congr rfl fun v2 _ =>
    Finset.sum_congr rfl fun v3 _ => ?_
  have hiff : (∃ m : Idx, comulCond u m v3 ∧ comulCond m v1 v2) ↔
      (∃ m : Idx, comulCond u v1 m ∧ comulCond m v2 v3) := by
    constructor
    · rintro ⟨m, h1, h2⟩
      obtain ⟨ma, hma⟩ := (bitSplit_assoc_iff u.a v1.a v2.a v3.a).mp ⟨m.a, h1.1, h2.1⟩
      obtain ⟨mb, hmb⟩ := (bitSplit_assoc_iff u.b v1.b v2.b v3.b).mp ⟨m.b, h1.2.1, h2.2.1⟩
      refine ⟨⟨ma, mb, v2.lam + v3.lam, u.r⟩, ?_, ?_⟩
      · refine ⟨hma.1, hmb.1, ?_, h2.2.2.2.1.trans h1.2.2.2.1, rfl⟩
        rw [← add_assoc, h2.2.2.1, h1.2.2.1]
      · exact ⟨hma.2, hmb.2, rfl, h2.2.2.2.2.trans h1.2.2.2.1, h1.2.2.2.2⟩
    · rintro ⟨m, h1, h2⟩
      obtain ⟨ma, hma⟩ := (bitSplit_assoc_iff u.a v1.a v2.a v3.a).mpr ⟨m.a, h1.1, h2.1⟩
      obtain ⟨mb, hmb⟩ := (bitSplit_assoc_iff u.b v1.b v2.b v3.b).mpr ⟨m.b, h1.2.1, h2.2.1⟩
      refine ⟨⟨ma, mb, v1.lam + v2.lam, u.r⟩, ?_, ?_⟩
      · refine ⟨hma.1, hmb.1, ?_, rfl, h2.2.2.2.2.trans h1.2.2.2.2⟩
        rw [add_assoc, h2.2.2.1, h1.2.2.1]
      · exact ⟨hma.2, hmb.2, rfl, h1.2.2.2.1, h2.2.2.2.1.trans h1.2.2.2.2⟩
  simp [hiff]

lemma comulH_rTensor_counit :
    counitH.rTensor H ∘ₗ comulH = TensorProduct.mk K K H 1 := by
  apply linearMap_ext_bH
  intro u
  simp only [LinearMap.comp_apply, comulH_bH, map_sum, TensorProduct.mk_apply]
  rw [Finset.sum_eq_single ⟨false, false, 0, u.r⟩]
  · rw [Finset.sum_eq_single u]
    · have hc : comulCond u ⟨false, false, 0, u.r⟩ u := by
        refine ⟨?_, ?_, zero_add _, rfl, rfl⟩
        · cases u.a <;> simp [bitSplit]
        · cases u.b <;> simp [bitSplit]
      rw [if_pos hc]
      simp [LinearMap.rTensor_tmul, counitH_bH]
    · intro w _ hw
      split_ifs with hc
      · exfalso; apply hw
        rcases w with ⟨wa, wb, wl, wr⟩
        rcases u with ⟨ua, ub, ul, ur⟩
        rcases hc with ⟨ha, hb, hlam, _, hr⟩
        simp only [zero_add] at ha hb hlam hr
        have ha' : wa = ua := by cases wa <;> cases ua <;> first | rfl | (exfalso; revert ha; decide)
        have hb' : wb = ub := by cases wb <;> cases ub <;> first | rfl | (exfalso; revert hb; decide)
        subst ha'; subst hb'; subst hlam; subst hr; rfl
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro v _ hv
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with hc
    · simp only [LinearMap.rTensor_tmul, counitH_bH]
      split_ifs with h0
      · exfalso; apply hv
        cases v; rcases h0 with ⟨rfl, rfl, rfl⟩
        have hr := hc.2.2.2.1; simp only at hr; subst hr; rfl
      · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma comulH_cocomm :
    (TensorProduct.comm K H H).toLinearMap ∘ₗ comulH = comulH := by
  apply linearMap_ext_bH
  intro u
  simp only [LinearMap.comp_apply, comulH_bH, map_sum, LinearEquiv.coe_coe]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hc : comulCond u w v
  · rw [if_pos hc, if_pos ((comulCond_comm u w v).mp hc), TensorProduct.comm_tmul]
  · rw [if_neg hc, if_neg (fun h => hc ((comulCond_comm u v w).mp h)), map_zero]

lemma comulH_lTensor_counit :
    counitH.lTensor H ∘ₗ comulH = (TensorProduct.mk K H K).flip 1 := by
  have h1 : counitH.lTensor H =
      (TensorProduct.comm K K H).toLinearMap ∘ₗ counitH.rTensor H ∘ₗ
        (TensorProduct.comm K H H).toLinearMap := by
    apply TensorProduct.ext'
    intro x y; simp
  rw [h1, LinearMap.comp_assoc, LinearMap.comp_assoc, comulH_cocomm, comulH_rTensor_counit]
  apply LinearMap.ext; intro x; simp

noncomputable instance instCoalgebraKH : Coalgebra K H where
  comul := comulH
  counit := counitH
  coassoc := comulH_coassoc
  rTensor_counit_comp_comul := comulH_rTensor_counit
  lTensor_counit_comp_comul := comulH_lTensor_counit

instance instIsCocommKH : Coalgebra.IsCocomm K H where
  comm_comp_comul := comulH_cocomm

lemma counitH_one : counitH (1 : H) = 1 := by
  change counitH oneH = 1
  unfold counitH oneH
  simp only [LinearMap.coe_mk, AddHom.coe_mk, true_and]
  rw [Z3.sum_univ_eq]
  have h0 : Z3.z0 = 0 := rfl
  have h1 : Z3.z1 ≠ 0 := by decide
  have h2 : Z3.z2 ≠ 0 := by decide
  simp [h0, h1, h2]

lemma counitH_mul (x y : H) : counitH (x * y) = counitH x * counitH y := by
  have hb : ∀ u v : Idx, counitH (bH u * bH v) = counitH (bH u) * counitH (bH v) := by
    intro u v
    rw [bH_mul, map_sum]
    simp only [map_smul, counitH_bH, smul_eq_mul]
    by_cases hu : u.a = false ∧ u.b = false ∧ u.lam = 0
    · by_cases hv : v.a = false ∧ v.b = false ∧ v.lam = 0
      · rw [if_pos hu, if_pos hv, mul_one]
        rw [Finset.sum_eq_single ⟨false, false, 0, u.r + v.r⟩]
        · simp [mulCoeff, hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2, Z3.wpowBool_false, mulXY]
        · intro w _ hw
          split_ifs with hw0
          · have hr : w.r ≠ u.r + v.r := fun heq => hw (by
              cases w; rcases hw0 with ⟨rfl, rfl, rfl⟩; simp only at heq; subst heq; rfl)
            simp [mulCoeff, hr]
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_pos hu, if_neg hv, mul_zero]
        refine Finset.sum_eq_zero fun w _ => ?_
        split_ifs with hw0
        · have hmc : mulCoeff u v w = 0 := by
            unfold mulCoeff
            split_ifs with h1
            · rw [hu.2.2] at h1
              rw [hu.1, hu.2.1, hu.2.2]
              have hvlam : v.lam = 0 := by simpa using h1.2.1
              have hxy : mulXY false false v.a v.b 0 w.a w.b = 0 := by
                simp only [mulXY]
                rw [if_neg]
                intro h2
                apply hv
                exact ⟨h2.1.symm.trans hw0.1, h2.2.symm.trans hw0.2.1, hvlam⟩
              rw [hxy, mul_zero]
            · rfl
          simp [hmc]
        · simp
    · rw [if_neg hu, zero_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs with hw0
      · have hmc : mulCoeff u v w = 0 := by
          unfold mulCoeff
          split_ifs with h1
          · have hulam : u.lam = 0 := h1.1.symm.trans hw0.2.2
            have hab : ¬ (u.a = false ∧ u.b = false) := fun h => hu ⟨h.1, h.2, hulam⟩
            have hxy : mulXY u.a u.b v.a v.b 0 false false = 0 := by
              cases ha : u.a <;> cases hb : u.b <;> cases v.a <;> cases v.b <;>
                first | (exfalso; exact hab ⟨ha, hb⟩) | rfl
            rw [hulam, hw0.1, hw0.2.1, hxy, mul_zero]
          · rfl
        simp [hmc]
      · simp
  rw [eq_sum_bH x, eq_sum_bH y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hb]; ring

lemma comulH_one : comulH (1 : H) = 1 := by
  have hone : (1 : H) = ∑ lam : F4, bH ⟨false, false, lam, 0⟩ := by
    apply H_ext; intro i
    rw [H_sum_apply]
    change oneH i = _
    unfold oneH
    by_cases h : i.a = false ∧ i.b = false ∧ i.r = 0
    · rw [if_pos h, Finset.sum_eq_single i.lam]
      · have hi : (⟨false, false, i.lam, 0⟩ : Idx) = i := by
          cases i; simp only at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
        rw [hi]; simp
      · intro lam _ hlam
        have hne : i ≠ ⟨false, false, lam, 0⟩ := fun heq => hlam (congrArg Idx.lam heq).symm
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun lam _ => ?_
      have hne : i ≠ ⟨false, false, lam, 0⟩ := fun heq => h (by rw [heq]; exact ⟨rfl, rfl, rfl⟩)
      simp [hne]
  have hone1 : (1 : H ⊗[K] H) = (1 : H) ⊗ₜ[K] (1 : H) := rfl
  rw [hone1, hone, map_sum, TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum, comulH_bH]
  have hlhs :
      (∑ lam : F4, ∑ v : Idx, ∑ w : Idx,
        if comulCond ⟨false, false, lam, 0⟩ v w then bH v ⊗ₜ[K] bH w else 0) =
      ∑ lam : F4, ∑ mu : F4,
        bH ⟨false, false, mu, 0⟩ ⊗ₜ[K] bH ⟨false, false, lam + mu, 0⟩ := by
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [sum_idx (f := fun v => ∑ w : Idx,
      if comulCond ⟨false, false, lam, 0⟩ v w then bH v ⊗ₜ[K] bH w else 0)]
    simp only [Fintype.sum_bool]
    have hkill : ∀ (va vb : Bool) (vl : F4) (vr : Z3),
        (va = true ∨ vb = true ∨ vr ≠ 0) →
        (∑ w : Idx, if comulCond ⟨false, false, lam, 0⟩ ⟨va, vb, vl, vr⟩ w then
          bH ⟨va, vb, vl, vr⟩ ⊗ₜ[K] bH w else 0) = 0 := by
      intro va vb vl vr hbad
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg]
      intro hc
      rcases hc with ⟨ha, hb, _, hr, _⟩
      simp only [bitSplit] at ha hb hr
      rcases hbad with rfl | rfl | hne
      · exact Bool.noConfusion ha.1
      · exact Bool.noConfusion hb.1
      · exact hne hr
    simp only [hkill true true _ _ (Or.inl rfl), hkill true false _ _ (Or.inl rfl),
      hkill false true _ _ (Or.inr (Or.inl rfl)), Finset.sum_const_zero, zero_add, add_zero]
    refine Finset.sum_congr rfl fun mu _ => ?_
    rw [Finset.sum_eq_single (0 : Z3)]
    · rw [Finset.sum_eq_single ⟨false, false, lam + mu, 0⟩]
      · have hc : comulCond ⟨false, false, lam, 0⟩ ⟨false, false, mu, 0⟩ ⟨false, false, lam + mu, 0⟩ := by
          refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
          calc
            mu + (lam + mu) = lam + (mu + mu) := by ring
            _ = lam + 0 := by rw [F4.add_self]
            _ = lam := add_zero _
        rw [if_pos hc]
      · intro w _ hw
        rw [if_neg]
        intro hc
        apply hw
        rcases w with ⟨wa, wb, wl, wr⟩; rcases hc with ⟨ha, hb, hlam, _, hr⟩
        simp only [bitSplit] at ha hb hlam hr
        rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩; subst hr
        have hwl : wl = lam + mu := by
          calc
            wl = (mu + wl) + mu := by rw [add_comm mu, add_assoc, F4.add_self, add_zero]
            _ = lam + mu := by rw [hlam]
        subst hwl; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr; exact hkill false false mu r (Or.inr (Or.inr hr))
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun mu _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight mu) _ _ (fun _ => rfl)

/-- Fast reduction of a `bitSplit` double sum over `Bool`. -/
lemma sum_bitSplit {M : Type*} [AddCommMonoid M] (a : Bool) (f : Bool → Bool → M) :
    (∑ x : Bool, ∑ y : Bool, if bitSplit a x y then f x y else 0) =
      match a with
      | false => f false false
      | true => f true false + f false true := by
  cases a <;> simp [bitSplit]

/-- Key `Bool`-level bialgebra identity for `mulXY`. -/
lemma mulXY_bialgebra (a1 b1 a2 b2 c1 d1 c2 d2 : Bool) (mu1 mu2 : F4) :
    (∑ c : Bool, ∑ d : Bool,
      if bitSplit c c1 c2 ∧ bitSplit d d1 d2 then
        mulXY a1 b1 a2 b2 (mu1 + mu2) c d
      else 0) =
    (∑ a11 : Bool, ∑ a12 : Bool, ∑ b11 : Bool, ∑ b12 : Bool,
      ∑ a21 : Bool, ∑ a22 : Bool, ∑ b21 : Bool, ∑ b22 : Bool,
      if bitSplit a1 a11 a12 ∧ bitSplit b1 b11 b12 ∧
          bitSplit a2 a21 a22 ∧ bitSplit b2 b21 b22 then
        mulXY a11 b11 a21 b21 mu1 c1 d1 * mulXY a12 b12 a22 b22 mu2 c2 d2
      else 0) := by
  have hL :
      (∑ c : Bool, ∑ d : Bool,
        if bitSplit c c1 c2 ∧ bitSplit d d1 d2 then
          mulXY a1 b1 a2 b2 (mu1 + mu2) c d
        else 0) =
      if (c1 && c2) = false ∧ (d1 && d2) = false then
        mulXY a1 b1 a2 b2 (mu1 + mu2) (c1 || c2) (d1 || d2)
      else 0 := by
    cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> simp [bitSplit]
  have hR :
      (∑ a11 : Bool, ∑ a12 : Bool, ∑ b11 : Bool, ∑ b12 : Bool,
        ∑ a21 : Bool, ∑ a22 : Bool, ∑ b21 : Bool, ∑ b22 : Bool,
        if bitSplit a1 a11 a12 ∧ bitSplit b1 b11 b12 ∧
            bitSplit a2 a21 a22 ∧ bitSplit b2 b21 b22 then
          mulXY a11 b11 a21 b21 mu1 c1 d1 * mulXY a12 b12 a22 b22 mu2 c2 d2
        else 0) =
      (∑ a11 : Bool, ∑ a12 : Bool, if bitSplit a1 a11 a12 then
        ∑ b11 : Bool, ∑ b12 : Bool, if bitSplit b1 b11 b12 then
          ∑ a21 : Bool, ∑ a22 : Bool, if bitSplit a2 a21 a22 then
            ∑ b21 : Bool, ∑ b22 : Bool, if bitSplit b2 b21 b22 then
              mulXY a11 b11 a21 b21 mu1 c1 d1 * mulXY a12 b12 a22 b22 mu2 c2 d2
            else 0
          else 0
        else 0
      else 0) := by
    refine Finset.sum_congr rfl fun a11 _ => Finset.sum_congr rfl fun a12 _ => ?_
    by_cases h1 : bitSplit a1 a11 a12
    · rw [if_pos h1]
      refine Finset.sum_congr rfl fun b11 _ => Finset.sum_congr rfl fun b12 _ => ?_
      by_cases h2 : bitSplit b1 b11 b12
      · rw [if_pos h2]
        refine Finset.sum_congr rfl fun a21 _ => Finset.sum_congr rfl fun a22 _ => ?_
        by_cases h3 : bitSplit a2 a21 a22
        · rw [if_pos h3]
          refine Finset.sum_congr rfl fun b21 _ => Finset.sum_congr rfl fun b22 _ => ?_
          simp [h1, h2, h3]
        · rw [if_neg h3]
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h3]
      · rw [if_neg h2]
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h2]
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [h1]
  rw [hL, hR]
  simp_rw [sum_bitSplit]
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    cases c1 <;> cases d1 <;> cases c2 <;> cases d2 <;>
    simp [mulXY, F4.add_self, add_comm]

private lemma comul_mulCoeff_eq (u v w1 w2 : Idx) :
    (∑ w : Idx, if comulCond w w1 w2 then mulCoeff u v w else 0) =
    ∑ u1 : Idx, ∑ u2 : Idx, ∑ v1 : Idx, ∑ v2 : Idx,
      if comulCond u u1 u2 ∧ comulCond v v1 v2 then
        mulCoeff u1 v1 w1 * mulCoeff u2 v2 w2 else 0 := by
  by_cases hcond : w1.lam + w2.lam = u.lam ∧ v.lam = Z3.wpow u.r * u.lam ∧
      w1.r = u.r + v.r ∧ w2.r = u.r + v.r
  · rcases hcond with ⟨hlam, hvl, hr1, hr2⟩
    have hlhs_f4 :
        (∑ w : Idx, if comulCond w w1 w2 then mulCoeff u v w else 0) =
        Z3.wpowBool u.r v.a *
          ∑ c : Bool, ∑ d : Bool,
            if bitSplit c w1.a w2.a ∧ bitSplit d w1.b w2.b then
              mulXY u.a u.b v.a v.b (w1.lam + w2.lam) c d
            else 0 := by
      rw [sum_idx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single u.lam]
      · rw [Finset.sum_eq_single (u.r + v.r)]
        · simp only [comulCond, mulCoeff, hlam, hvl, hr1, hr2, and_self, and_true, ite_true]
          split_ifs <;> simp
        · intro wr _ hwr
          simp [comulCond, hr1, Ne.symm hwr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro wl _ hwl
        refine Finset.sum_eq_zero fun wr _ => ?_
        simp [mulCoeff, hwl]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs_f4' :
        (∑ u1 : Idx, ∑ u2 : Idx, ∑ v1 : Idx, ∑ v2 : Idx,
          if comulCond u u1 u2 ∧ comulCond v v1 v2 then
            mulCoeff u1 v1 w1 * mulCoeff u2 v2 w2 else 0) =
        Z3.wpowBool u.r v.a *
          ∑ a11 : Bool, ∑ a12 : Bool, ∑ b11 : Bool, ∑ b12 : Bool,
            ∑ a21 : Bool, ∑ a22 : Bool, ∑ b21 : Bool, ∑ b22 : Bool,
            if bitSplit u.a a11 a12 ∧ bitSplit u.b b11 b12 ∧
                bitSplit v.a a21 a22 ∧ bitSplit v.b b21 b22 then
              mulXY a11 b11 a21 b21 w1.lam w1.a w1.b *
                mulXY a12 b12 a22 b22 w2.lam w2.a w2.b
            else 0 := by
      have hlam_v : Z3.wpow u.r * w1.lam + Z3.wpow u.r * w2.lam = v.lam := by
        rw [← mul_add, hlam, hvl]
      have collapse : ∀ (g : Idx → F4) (lam0 : F4) (r0 : Z3),
          (∀ i : Idx, (i.lam ≠ lam0 ∨ i.r ≠ r0) → g i = 0) →
          ∑ i : Idx, g i = ∑ a : Bool, ∑ b : Bool, g ⟨a, b, lam0, r0⟩ := by
        intro g lam0 r0 hg
        rw [sum_idx]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single lam0]
        · rw [Finset.sum_eq_single r0]
          · intro r _ hr; exact hg _ (Or.inr hr)
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro l _ hl
          exact Finset.sum_eq_zero fun r _ => hg _ (Or.inl hl)
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 :
          (∑ u1 : Idx, ∑ u2 : Idx, ∑ v1 : Idx, ∑ v2 : Idx,
            if comulCond u u1 u2 ∧ comulCond v v1 v2 then
              mulCoeff u1 v1 w1 * mulCoeff u2 v2 w2 else 0) =
          ∑ a11 : Bool, ∑ b11 : Bool, ∑ a12 : Bool, ∑ b12 : Bool,
            ∑ a21 : Bool, ∑ b21 : Bool, ∑ a22 : Bool, ∑ b22 : Bool,
            if bitSplit u.a a11 a12 ∧ bitSplit u.b b11 b12 ∧
                bitSplit v.a a21 a22 ∧ bitSplit v.b b21 b22 then
              Z3.wpowBool u.r v.a *
                (mulXY a11 b11 a21 b21 w1.lam w1.a w1.b *
                  mulXY a12 b12 a22 b22 w2.lam w2.a w2.b)
            else 0 := by
        rw [collapse _ w1.lam u.r (by
          intro u1 hu1
          refine Finset.sum_eq_zero fun u2 _ => Finset.sum_eq_zero fun v1 _ =>
            Finset.sum_eq_zero fun v2 _ => ?_
          split_ifs with hc
          · rcases hu1 with hne | hne
            · simp [mulCoeff, Ne.symm hne]
            · exact absurd hc.1.2.2.2.1 hne
          · rfl)]
        refine Finset.sum_congr rfl fun a11 _ => Finset.sum_congr rfl fun b11 _ => ?_
        rw [collapse _ w2.lam u.r (by
          intro u2 hu2
          refine Finset.sum_eq_zero fun v1 _ => Finset.sum_eq_zero fun v2 _ => ?_
          split_ifs with hc
          · rcases hu2 with hne | hne
            · simp [mulCoeff, Ne.symm hne]
            · exact absurd hc.1.2.2.2.2 hne
          · rfl)]
        refine Finset.sum_congr rfl fun a12 _ => Finset.sum_congr rfl fun b12 _ => ?_
        rw [collapse _ (Z3.wpow u.r * w1.lam) v.r (by
          intro v1 hv1
          refine Finset.sum_eq_zero fun v2 _ => ?_
          split_ifs with hc
          · rcases hv1 with hne | hne
            · simp [mulCoeff, hne]
            · exact absurd hc.2.2.2.2.1 hne
          · rfl)]
        refine Finset.sum_congr rfl fun a21 _ => Finset.sum_congr rfl fun b21 _ => ?_
        rw [collapse _ (Z3.wpow u.r * w2.lam) v.r (by
          intro v2 hv2
          split_ifs with hc
          · rcases hv2 with hne | hne
            · simp [mulCoeff, hne]
            · exact absurd hc.2.2.2.2.2 hne
          · rfl)]
        refine Finset.sum_congr rfl fun a22 _ => Finset.sum_congr rfl fun b22 _ => ?_
        simp only [comulCond, mulCoeff, hlam, hlam_v, hr1, hr2, and_self, and_true, ite_true]
        by_cases h4 : bitSplit u.a a11 a12 ∧ bitSplit u.b b11 b12 ∧
            bitSplit v.a a21 a22 ∧ bitSplit v.b b21 b22
        · rw [if_pos h4, if_pos ⟨⟨h4.1, h4.2.1⟩, ⟨h4.2.2.1, h4.2.2.2⟩⟩]
          have hw : Z3.wpowBool u.r a21 * Z3.wpowBool u.r a22 = Z3.wpowBool u.r v.a := by
            have hs := h4.2.2.1
            cases va : v.a <;> cases a21 <;> cases a22 <;>
              simp [va, bitSplit, Z3.wpowBool] at hs ⊢
          calc
            Z3.wpowBool u.r a21 * mulXY a11 b11 a21 b21 w1.lam w1.a w1.b *
                (Z3.wpowBool u.r a22 * mulXY a12 b12 a22 b22 w2.lam w2.a w2.b)
              = (Z3.wpowBool u.r a21 * Z3.wpowBool u.r a22) *
                  (mulXY a11 b11 a21 b21 w1.lam w1.a w1.b *
                    mulXY a12 b12 a22 b22 w2.lam w2.a w2.b) := by ring
            _ = Z3.wpowBool u.r v.a *
                  (mulXY a11 b11 a21 b21 w1.lam w1.a w1.b *
                    mulXY a12 b12 a22 b22 w2.lam w2.a w2.b) := by rw [hw]
        · rw [if_neg h4, if_neg (fun h => h4 ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩)]
      rw [h1]
      have hpull : ∀ (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → F4),
          (∑ a11, ∑ b11, ∑ a12, ∑ b12, ∑ a21, ∑ b21, ∑ a22, ∑ b22,
            if bitSplit u.a a11 a12 ∧ bitSplit u.b b11 b12 ∧ bitSplit v.a a21 a22 ∧ bitSplit v.b b21 b22 then
              Z3.wpowBool u.r v.a * f a11 b11 a12 b12 a21 b21 a22 b22 else 0) =
          Z3.wpowBool u.r v.a *
            ∑ a11, ∑ b11, ∑ a12, ∑ b12, ∑ a21, ∑ b21, ∑ a22, ∑ b22,
              if bitSplit u.a a11 a12 ∧ bitSplit u.b b11 b12 ∧ bitSplit v.a a21 a22 ∧ bitSplit v.b b21 b22 then
                f a11 b11 a12 b12 a21 b21 a22 b22 else 0 := by
        intro f
        simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [hpull]
      refine congrArg (Z3.wpowBool u.r v.a * ·) ?_
      refine Finset.sum_congr rfl fun a11 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a12 _ => Finset.sum_congr rfl fun b11 _ =>
        Finset.sum_congr rfl fun b12 _ => Finset.sum_congr rfl fun a21 _ => ?_
      rw [Finset.sum_comm]
    rw [hlhs_f4, hrhs_f4', mulXY_bialgebra]
  · have hL0 : (∑ w : Idx, if comulCond w w1 w2 then mulCoeff u v w else 0) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs with hc
      · unfold mulCoeff
        rw [if_neg]
        intro hm
        apply hcond
        refine ⟨hc.2.2.1.trans hm.1, hm.2.1, hc.2.2.2.1.trans hm.2.2, hc.2.2.2.2.trans hm.2.2⟩
      · rfl
    have hR0 :
        (∑ u1 : Idx, ∑ u2 : Idx, ∑ v1 : Idx, ∑ v2 : Idx,
          if comulCond u u1 u2 ∧ comulCond v v1 v2 then
            mulCoeff u1 v1 w1 * mulCoeff u2 v2 w2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u1 _ => Finset.sum_eq_zero fun u2 _ =>
        Finset.sum_eq_zero fun v1 _ => Finset.sum_eq_zero fun v2 _ => ?_
      split_ifs with hc
      · unfold mulCoeff
        split_ifs with hm1 hm2
        · exfalso; apply hcond
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hm1.1, hm2.1, hc.1.2.2.1]
          · rw [← hc.2.2.2.1, hm1.2.1, hm2.2.1, hc.1.2.2.2.1, hc.1.2.2.2.2,
              ← mul_add, hc.1.2.2.1]
          · rw [hm1.2.2, hc.1.2.2.2.1, hc.2.2.2.2.1]
          · rw [hm2.2.2, hc.1.2.2.2.2, hc.2.2.2.2.2]
        · simp
        · simp
        · simp
      · rfl
    rw [hL0, hR0]

lemma comulH_mul_bH (u v : Idx) : comulH (bH u * bH v) = comulH (bH u) * comulH (bH v) := by
  have expand_lhs :
      comulH (bH u * bH v) =
      ∑ w1 : Idx, ∑ w2 : Idx,
        (∑ w : Idx, if comulCond w w1 w2 then ι (mulCoeff u v w) else 0) •
          (bH w1 ⊗ₜ[K] bH w2) := by
    rw [bH_mul, map_sum]
    simp_rw [map_smul, comulH_bH, Finset.smul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ w1 : Idx, ∑ w : Idx, ∑ w2 : Idx,
          ι (mulCoeff u v w) • (if comulCond w w1 w2 then bH w1 ⊗ₜ[K] bH w2 else 0)
        = ∑ w1 : Idx, ∑ w2 : Idx, ∑ w : Idx,
          (if comulCond w w1 w2 then ι (mulCoeff u v w) else 0) • (bH w1 ⊗ₜ[K] bH w2) := by
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w2 _ => Finset.sum_congr rfl fun w _ => ?_
          split_ifs <;> simp
      _ = ∑ w1 : Idx, ∑ w2 : Idx,
          (∑ w : Idx, if comulCond w w1 w2 then ι (mulCoeff u v w) else 0) •
            (bH w1 ⊗ₜ[K] bH w2) := by
          refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
          rw [Finset.sum_smul]
  have expand_rhs :
      comulH (bH u) * comulH (bH v) =
      ∑ w1 : Idx, ∑ w2 : Idx,
        (∑ u1 : Idx, ∑ u2 : Idx, ∑ v1 : Idx, ∑ v2 : Idx,
          if comulCond u u1 u2 ∧ comulCond v v1 v2 then
            ι (mulCoeff u1 v1 w1 * mulCoeff u2 v2 w2) else 0) •
          (bH w1 ⊗ₜ[K] bH w2) := by
    rw [comulH_bH, comulH_bH]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hterm : ∀ u1 u2 v1 v2 : Idx,
        (if comulCond u u1 u2 then bH u1 ⊗ₜ[K] bH u2 else 0) *
          (if comulCond v v1 v2 then bH v1 ⊗ₜ[K] bH v2 else 0) =
        ∑ w1 : Idx, ∑ w2 : Idx,
          (if comulCond u u1 u2 ∧ comulCond v v1 v2 then
            ι (mulCoeff u1 v1 w1 * mulCoeff u2 v2 w2) else 0) •
            (bH w1 ⊗ₜ[K] bH w2) := by
      intro u1 u2 v1 v2
      by_cases h1 : comulCond u u1 u2
      · by_cases h2 : comulCond v v1 v2
        · rw [if_pos h1, if_pos h2, Algebra.TensorProduct.tmul_mul_tmul, bH_mul, bH_mul,
            TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun w1 _ => ?_
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun w2 _ => ?_
          rw [if_pos ⟨h1, h2⟩, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
            smul_smul, map_mul, mul_comm]
        · rw [if_pos h1, if_neg h2, mul_zero]
          symm
          refine Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun w2 _ => ?_
          simp only [h2, and_false, ite_false, zero_smul]
      · rw [if_neg h1, zero_mul]
        symm
        refine Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun w2 _ => ?_
        simp only [h1, false_and, ite_false, zero_smul]
    simp_rw [hterm]
    have swap4 : ∀ (F : Idx → Idx → Idx → Idx → Idx → Idx → H ⊗[K] H),
        (∑ u1, ∑ u2, ∑ v1, ∑ v2, ∑ w1, ∑ w2, F u1 u2 v1 v2 w1 w2) =
        ∑ w1, ∑ w2, ∑ u1, ∑ u2, ∑ v1, ∑ v2, F u1 u2 v1 v2 w1 w2 := by
      intro F
      calc
        ∑ u1, ∑ u2, ∑ v1, ∑ v2, ∑ w1, ∑ w2, F u1 u2 v1 v2 w1 w2
          = ∑ u1, ∑ u2, ∑ v1, ∑ w1, ∑ v2, ∑ w2, F u1 u2 v1 v2 w1 w2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u1, ∑ u2, ∑ w1, ∑ v1, ∑ v2, ∑ w2, F u1 u2 v1 v2 w1 w2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u1, ∑ w1, ∑ u2, ∑ v1, ∑ v2, ∑ w2, F u1 u2 v1 v2 w1 w2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w1, ∑ u1, ∑ u2, ∑ v1, ∑ v2, ∑ w2, F u1 u2 v1 v2 w1 w2 := Finset.sum_comm
        _ = ∑ w1, ∑ u1, ∑ u2, ∑ v1, ∑ w2, ∑ v2, F u1 u2 v1 v2 w1 w2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w1, ∑ u1, ∑ u2, ∑ w2, ∑ v1, ∑ v2, F u1 u2 v1 v2 w1 w2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w1, ∑ u1, ∑ w2, ∑ u2, ∑ v1, ∑ v2, F u1 u2 v1 v2 w1 w2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w1, ∑ w2, ∑ u1, ∑ u2, ∑ v1, ∑ v2, F u1 u2 v1 v2 w1 w2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [swap4]
    refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
    simp_rw [Finset.sum_smul]
  rw [expand_lhs, expand_rhs]
  refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => ?_
  refine congrArg (· • (bH w1 ⊗ₜ[K] bH w2)) ?_
  have hL :
      (∑ w : Idx, if comulCond w w1 w2 then ι (mulCoeff u v w) else 0) =
      ι (∑ w : Idx, if comulCond w w1 w2 then mulCoeff u v w else 0) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
  have hR :
      (∑ u1 : Idx, ∑ u2 : Idx, ∑ v1 : Idx, ∑ v2 : Idx,
        if comulCond u u1 u2 ∧ comulCond v v1 v2 then
          ι (mulCoeff u1 v1 w1 * mulCoeff u2 v2 w2) else 0) =
      ι (∑ u1 : Idx, ∑ u2 : Idx, ∑ v1 : Idx, ∑ v2 : Idx,
        if comulCond u u1 u2 ∧ comulCond v v1 v2 then
          mulCoeff u1 v1 w1 * mulCoeff u2 v2 w2 else 0) := by
    simp_rw [map_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  rw [hL, hR, comul_mulCoeff_eq]

lemma comulH_mul (x y : H) : comulH (x * y) = comulH x * comulH y := by
  have h1 : ∀ u : Idx, comulH.comp (LinearMap.mulLeft K (bH u)) =
      (LinearMap.mulLeft K (comulH (bH u))).comp comulH := fun u =>
    linearMap_ext_bH fun v => comulH_mul_bH u v
  have h2 : comulH.comp (LinearMap.mulRight K y) =
      (LinearMap.mulRight K (comulH y)).comp comulH :=
    linearMap_ext_bH fun u => LinearMap.congr_fun (h1 u) y
  exact LinearMap.congr_fun h2 x

noncomputable instance instBialgebraKH : Bialgebra K H :=
  Bialgebra.mk' K H counitH_one (fun {a b} => counitH_mul a b) comulH_one
    (fun {a b} => comulH_mul a b)

/-- Antipode on `H`. -/
noncomputable def antipodeHRaw : H →ₗ[K] H where
  toFun x := ∑ u : Idx, x u •
    (ι (Z3.wpowBool (-u.r) u.a) • bH ⟨u.a, u.b, Z3.wpow u.r * u.lam, -u.r⟩ +
      if u.a = true ∧ u.b = true then
        ι (Z3.wpowBool (-u.r) u.a * (Z3.wpow u.r * u.lam)) •
          bH ⟨false, false, Z3.wpow u.r * u.lam, -u.r⟩
      else 0)
  map_add' x y := by
    change (∑ u : Idx, (x u + y u) • _) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ u : Idx, (c * x u) • _) = _
    simp only [mul_smul, RingHom.id_apply, Finset.smul_sum]

noncomputable def antipodeH : H →ₗ[K] H :=
  Classical.choose (⟨antipodeHRaw, rfl⟩ : ∃ f : H →ₗ[K] H, f = antipodeHRaw)

lemma antipodeH_eq : antipodeH = antipodeHRaw :=
  Classical.choose_spec (⟨antipodeHRaw, rfl⟩ : ∃ f : H →ₗ[K] H, f = antipodeHRaw)

lemma antipodeH_bH (u : Idx) :
    antipodeH (bH u) =
      ι (Z3.wpowBool (-u.r) u.a) • bH ⟨u.a, u.b, Z3.wpow u.r * u.lam, -u.r⟩ +
      if u.a = true ∧ u.b = true then
        ι (Z3.wpowBool (-u.r) u.a * (Z3.wpow u.r * u.lam)) •
          bH ⟨false, false, Z3.wpow u.r * u.lam, -u.r⟩
      else 0 := by
  rw [antipodeH_eq]
  unfold antipodeHRaw
  simp only [LinearMap.coe_mk, AddHom.coe_mk, bH_apply]
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hu'; simp [hu']
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma mulXY_antipode_left (a b c d : Bool) (nu : F4) :
    (∑ a1 : Bool, ∑ a2 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
      if bitSplit a a1 a2 ∧ bitSplit b b1 b2 then
        mulXY a1 b1 a2 b2 nu c d +
          (if a1 = true ∧ b1 = true then nu * mulXY false false a2 b2 nu c d else 0)
      else 0) =
    if a = false ∧ b = false ∧ c = false ∧ d = false then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [bitSplit, mulXY, F4.add_self]

lemma mulXY_antipode_right (a b c d : Bool) (nu : F4) :
    (∑ a1 : Bool, ∑ a2 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
      if bitSplit a a1 a2 ∧ bitSplit b b1 b2 then
        mulXY a1 b1 a2 b2 nu c d +
          (if a2 = true ∧ b2 = true then nu * mulXY a1 b1 false false nu c d else 0)
      else 0) =
    if a = false ∧ b = false ∧ c = false ∧ d = false then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [bitSplit, mulXY, F4.add_self]

lemma antipodeH_left :
    LinearMap.mul' K H ∘ₗ antipodeH.rTensor H ∘ₗ comulH =
      Algebra.linearMap K H ∘ₗ counitH := by
  apply linearMap_ext_bH
  intro u
  simp only [LinearMap.comp_apply, comulH_bH, map_sum, counitH_bH]
  have h1 :
      (∑ v : Idx, ∑ w : Idx,
        (LinearMap.mul' K H)
          ((antipodeH.rTensor H) (if comulCond u v w then bH v ⊗ₜ[K] bH w else 0))) =
      ∑ v : Idx, ∑ w : Idx,
        if comulCond u v w then antipodeH (bH v) * bH w else 0 := by
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [h1]
  apply H_ext; intro t
  rw [H_sum_apply]
  simp_rw [H_sum_apply]
  have hterm : ∀ v w : Idx,
      (if comulCond u v w then antipodeH (bH v) * bH w else 0) t =
      if comulCond u v w then
        ι (Z3.wpowBool (-v.r) v.a *
          (mulCoeff ⟨v.a, v.b, Z3.wpow v.r * v.lam, -v.r⟩ w t +
            if v.a = true ∧ v.b = true then
              (Z3.wpow v.r * v.lam) *
                mulCoeff ⟨false, false, Z3.wpow v.r * v.lam, -v.r⟩ w t
            else 0))
      else 0 := by
    intro v w
    by_cases hc : comulCond u v w
    · rw [if_pos hc, if_pos hc, antipodeH_bH, add_mul, smul_mul_assoc, bH_mul]
      by_cases hab : v.a = true ∧ v.b = true
      · rw [if_pos hab, if_pos hab, smul_mul_assoc, bH_mul]
        simp only [H_add_apply, H_smul_apply, H_sum_apply, bH_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_add, map_mul]
        ring
      · rw [if_neg hab, if_neg hab, zero_mul, add_zero, add_zero]
        simp only [H_smul_apply, H_sum_apply, bH_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_mul]
    · rw [if_neg hc, if_neg hc]; rfl
  simp_rw [hterm]
  have hsum_ι :
      (∑ v : Idx, ∑ w : Idx,
        if comulCond u v w then
          ι (Z3.wpowBool (-v.r) v.a *
            (mulCoeff ⟨v.a, v.b, Z3.wpow v.r * v.lam, -v.r⟩ w t +
              if v.a = true ∧ v.b = true then
                (Z3.wpow v.r * v.lam) *
                  mulCoeff ⟨false, false, Z3.wpow v.r * v.lam, -v.r⟩ w t
              else 0))
        else 0) =
      ι (∑ v : Idx, ∑ w : Idx,
        if comulCond u v w then
          Z3.wpowBool (-v.r) v.a *
            (mulCoeff ⟨v.a, v.b, Z3.wpow v.r * v.lam, -v.r⟩ w t +
              if v.a = true ∧ v.b = true then
                (Z3.wpow v.r * v.lam) *
                  mulCoeff ⟨false, false, Z3.wpow v.r * v.lam, -v.r⟩ w t
              else 0)
        else 0) := by
    simp_rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
      split_ifs <;> simp
  rw [hsum_ι]
  have hrhs :
      (Algebra.linearMap K H (if u.a = false ∧ u.b = false ∧ u.lam = 0 then (1 : K) else 0)) t =
      ι (if u.a = false ∧ u.b = false ∧ u.lam = 0 ∧ t.a = false ∧ t.b = false ∧ t.r = 0 then 1 else 0) := by
    change ((if u.a = false ∧ u.b = false ∧ u.lam = 0 then (1 : K) else 0) • oneH) t = _
    rw [H_smul_apply]
    unfold oneH
    by_cases h1 : u.a = false ∧ u.b = false ∧ u.lam = 0
    · by_cases h2 : t.a = false ∧ t.b = false ∧ t.r = 0
      · simp [h1, h2]
      · simp [h1, h2]
    · have h12 : ¬ (u.a = false ∧ u.b = false ∧ u.lam = 0 ∧ t.a = false ∧ t.b = false ∧ t.r = 0) :=
        fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
      simp [h1, h12]
  rw [hrhs]
  congr 1
  -- Evaluate the F4 sum!
  by_cases hcond : u.lam = 0 ∧ t.r = 0
  · rcases hcond with ⟨hulam, htr⟩
    have collapse : ∀ (g : Idx → F4) (lam0 : F4) (r0 : Z3),
        (∀ i : Idx, (i.lam ≠ lam0 ∨ i.r ≠ r0) → g i = 0) →
        ∑ i : Idx, g i = ∑ a : Bool, ∑ b : Bool, g ⟨a, b, lam0, r0⟩ := by
      intro g lam0 r0 hg
      rw [sum_idx]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single lam0]
      · rw [Finset.sum_eq_single r0]
        · intro r _ hr; exact hg _ (Or.inr hr)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l _ hl; exact Finset.sum_eq_zero fun r _ => hg _ (Or.inl hl)
      · intro h; exact absurd (Finset.mem_univ _) h
    let mu0 : F4 := Z3.wpow (-u.r) * t.lam
    have hmu0 : Z3.wpow u.r * mu0 = t.lam := by
      dsimp [mu0]; rw [← mul_assoc, Z3.wpow_mul_neg, one_mul]
    rw [collapse _ mu0 u.r (by
      intro v hv
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hc : comulCond u v w
      · rw [if_pos hc]
        rcases hv with hne | hne
        · have hne' : t.lam ≠ Z3.wpow v.r * v.lam := by
            intro heq; apply hne
            have hvr := hc.2.2.2.1
            rw [hvr] at heq
            dsimp [mu0]; rw [heq, ← mul_assoc, Z3.wpow_neg_mul, one_mul]
          simp [mulCoeff, hne']
        · exact absurd hc.2.2.2.1 hne
      · rw [if_neg hc])]
    have hstep :
        (∑ a1 : Bool, ∑ b1 : Bool, ∑ w : Idx,
          if comulCond u ⟨a1, b1, mu0, u.r⟩ w then
            Z3.wpowBool (-u.r) a1 *
              (mulCoeff ⟨a1, b1, Z3.wpow u.r * mu0, -u.r⟩ w t +
                if a1 = true ∧ b1 = true then
                  (Z3.wpow u.r * mu0) *
                    mulCoeff ⟨false, false, Z3.wpow u.r * mu0, -u.r⟩ w t
                else 0)
          else 0) =
        Z3.wpowBool (-u.r) u.a *
          ∑ a1 : Bool, ∑ a2 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
            if bitSplit u.a a1 a2 ∧ bitSplit u.b b1 b2 then
              mulXY a1 b1 a2 b2 t.lam t.a t.b +
                (if a1 = true ∧ b1 = true then t.lam * mulXY false false a2 b2 t.lam t.a t.b else 0)
            else 0 := by
      have hsub : ∀ a1 b1 : Bool,
          (∑ w : Idx,
            if comulCond u ⟨a1, b1, mu0, u.r⟩ w then
              Z3.wpowBool (-u.r) a1 *
                (mulCoeff ⟨a1, b1, Z3.wpow u.r * mu0, -u.r⟩ w t +
                  if a1 = true ∧ b1 = true then
                    (Z3.wpow u.r * mu0) *
                      mulCoeff ⟨false, false, Z3.wpow u.r * mu0, -u.r⟩ w t
                  else 0)
            else 0) =
          ∑ a2 : Bool, ∑ b2 : Bool,
            if bitSplit u.a a1 a2 ∧ bitSplit u.b b1 b2 then
              Z3.wpowBool (-u.r) u.a *
                (mulXY a1 b1 a2 b2 t.lam t.a t.b +
                  (if a1 = true ∧ b1 = true then t.lam * mulXY false false a2 b2 t.lam t.a t.b else 0))
            else 0 := by
        intro a1 b1
        rw [collapse _ mu0 u.r (by
          intro w hw
          by_cases hc : comulCond u ⟨a1, b1, mu0, u.r⟩ w
          · rw [if_pos hc]
            rcases hw with hne | hne
            · exfalso; apply hne
              have hl := hc.2.2.1; rw [hulam] at hl
              calc
                w.lam = mu0 + (mu0 + w.lam) := by rw [← add_assoc, F4.add_self, zero_add]
                _ = mu0 + 0 := by rw [hl]
                _ = mu0 := add_zero _
            · exact absurd hc.2.2.2.2 hne
          · rw [if_neg hc])]
        refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
        simp only [comulCond, hulam, F4.add_self, and_self, and_true, hmu0, mulCoeff, htr,
          neg_add_cancel, mul_ite, mul_zero]
        have hmu0' : mu0 = Z3.wpow (-u.r) * t.lam := rfl
        simp only [hmu0', and_self, ite_true]
        split_ifs with h1 h2
        · have hw : Z3.wpowBool (-u.r) a1 * Z3.wpowBool (-u.r) a2 = Z3.wpowBool (-u.r) u.a := by
            have hs := h1.1
            cases ua : u.a <;> cases a1 <;> cases a2 <;> simp [ua, bitSplit, Z3.wpowBool] at hs ⊢
          rw [← hw]; ring
        · have hw : Z3.wpowBool (-u.r) a1 * Z3.wpowBool (-u.r) a2 = Z3.wpowBool (-u.r) u.a := by
            have hs := h1.1
            cases ua : u.a <;> cases a1 <;> cases a2 <;> simp [ua, bitSplit, Z3.wpowBool] at hs ⊢
          rw [← hw]; ring
        · rfl
      simp_rw [hsub, ← mul_ite_zero, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
    rw [hstep, mulXY_antipode_left]
    by_cases h0 : u.a = false ∧ u.b = false ∧ t.a = false ∧ t.b = false
    · rcases h0 with ⟨hua, hub, hta, htb⟩
      simp [hua, hub, hulam, hta, htb, htr, Z3.wpowBool_false]
    · rw [if_neg h0, mul_zero, if_neg]
      intro h; apply h0; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · rw [if_neg (fun h => hcond ⟨h.2.2.1, h.2.2.2.2.2⟩)]
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases hc : comulCond u v w
    · rw [if_pos hc]
      have hzero : ∀ (a' b' : Bool), mulCoeff ⟨a', b', Z3.wpow v.r * v.lam, -v.r⟩ w t = 0 := by
        intro a' b'
        unfold mulCoeff
        rw [if_neg]
        intro hm
        apply hcond
        refine ⟨?_, ?_⟩
        · have hwl : w.lam = v.lam := by
            have h21 := hm.2.1; dsimp only at h21
            rw [h21, ← mul_assoc, Z3.wpow_neg_mul, one_mul]
          rw [← hc.2.2.1, hwl, F4.add_self]
        · have h22 := hm.2.2; dsimp only at h22
          rw [h22, hc.2.2.2.1, hc.2.2.2.2, neg_add_cancel]
      simp [hzero]
    · rw [if_neg hc]

lemma antipodeH_right :
    LinearMap.mul' K H ∘ₗ antipodeH.lTensor H ∘ₗ comulH =
      Algebra.linearMap K H ∘ₗ counitH := by
  apply linearMap_ext_bH
  intro u
  simp only [LinearMap.comp_apply, comulH_bH, map_sum, counitH_bH]
  have h1 :
      (∑ v : Idx, ∑ w : Idx,
        (LinearMap.mul' K H)
          ((antipodeH.lTensor H) (if comulCond u v w then bH v ⊗ₜ[K] bH w else 0))) =
      ∑ v : Idx, ∑ w : Idx,
        if comulCond u v w then bH v * antipodeH (bH w) else 0 := by
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [h1]
  apply H_ext; intro t
  rw [H_sum_apply]
  simp_rw [H_sum_apply]
  have hterm : ∀ v w : Idx,
      (if comulCond u v w then bH v * antipodeH (bH w) else 0) t =
      if comulCond u v w then
        ι (Z3.wpowBool (-w.r) w.a *
          (mulCoeff v ⟨w.a, w.b, Z3.wpow w.r * w.lam, -w.r⟩ t +
            if w.a = true ∧ w.b = true then
              (Z3.wpow w.r * w.lam) *
                mulCoeff v ⟨false, false, Z3.wpow w.r * w.lam, -w.r⟩ t
            else 0))
      else 0 := by
    intro v w
    by_cases hc : comulCond u v w
    · rw [if_pos hc, if_pos hc, antipodeH_bH, mul_add, mul_smul_comm, bH_mul]
      by_cases hab : w.a = true ∧ w.b = true
      · rw [if_pos hab, if_pos hab, mul_smul_comm, bH_mul]
        simp only [H_add_apply, H_smul_apply, H_sum_apply, bH_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_add, map_mul]
        ring
      · rw [if_neg hab, if_neg hab, mul_zero, add_zero, add_zero]
        simp only [H_smul_apply, H_sum_apply, bH_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_mul]
    · rw [if_neg hc, if_neg hc]; rfl
  simp_rw [hterm]
  have hsum_ι :
      (∑ v : Idx, ∑ w : Idx,
        if comulCond u v w then
          ι (Z3.wpowBool (-w.r) w.a *
            (mulCoeff v ⟨w.a, w.b, Z3.wpow w.r * w.lam, -w.r⟩ t +
              if w.a = true ∧ w.b = true then
                (Z3.wpow w.r * w.lam) *
                  mulCoeff v ⟨false, false, Z3.wpow w.r * w.lam, -w.r⟩ t
              else 0))
        else 0) =
      ι (∑ v : Idx, ∑ w : Idx,
        if comulCond u v w then
          Z3.wpowBool (-w.r) w.a *
            (mulCoeff v ⟨w.a, w.b, Z3.wpow w.r * w.lam, -w.r⟩ t +
              if w.a = true ∧ w.b = true then
                (Z3.wpow w.r * w.lam) *
                  mulCoeff v ⟨false, false, Z3.wpow w.r * w.lam, -w.r⟩ t
              else 0)
        else 0) := by
    simp_rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
      split_ifs <;> simp
  rw [hsum_ι]
  have hrhs :
      (Algebra.linearMap K H (if u.a = false ∧ u.b = false ∧ u.lam = 0 then (1 : K) else 0)) t =
      ι (if u.a = false ∧ u.b = false ∧ u.lam = 0 ∧ t.a = false ∧ t.b = false ∧ t.r = 0 then 1 else 0) := by
    change ((if u.a = false ∧ u.b = false ∧ u.lam = 0 then (1 : K) else 0) • oneH) t = _
    rw [H_smul_apply]
    unfold oneH
    by_cases h1 : u.a = false ∧ u.b = false ∧ u.lam = 0
    · by_cases h2 : t.a = false ∧ t.b = false ∧ t.r = 0
      · simp [h1, h2]
      · simp [h1, h2]
    · have h12 : ¬ (u.a = false ∧ u.b = false ∧ u.lam = 0 ∧ t.a = false ∧ t.b = false ∧ t.r = 0) :=
        fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
      simp [h1, h12]
  rw [hrhs]
  congr 1
  by_cases hcond : u.lam = 0 ∧ t.r = 0
  · rcases hcond with ⟨hulam, htr⟩
    have collapse : ∀ (g : Idx → F4) (lam0 : F4) (r0 : Z3),
        (∀ i : Idx, (i.lam ≠ lam0 ∨ i.r ≠ r0) → g i = 0) →
        ∑ i : Idx, g i = ∑ a : Bool, ∑ b : Bool, g ⟨a, b, lam0, r0⟩ := by
      intro g lam0 r0 hg
      rw [sum_idx]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single lam0]
      · rw [Finset.sum_eq_single r0]
        · intro r _ hr; exact hg _ (Or.inr hr)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l _ hl; exact Finset.sum_eq_zero fun r _ => hg _ (Or.inl hl)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [collapse _ t.lam u.r (by
      intro v hv
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hc : comulCond u v w
      · rw [if_pos hc]
        rcases hv with hne | hne
        · simp [mulCoeff, Ne.symm hne]
        · exact absurd hc.2.2.2.1 hne
      · rw [if_neg hc])]
    have hsub : ∀ a1 b1 : Bool,
        (∑ w : Idx,
          if comulCond u ⟨a1, b1, t.lam, u.r⟩ w then
            Z3.wpowBool (-w.r) w.a *
              (mulCoeff ⟨a1, b1, t.lam, u.r⟩ ⟨w.a, w.b, Z3.wpow w.r * w.lam, -w.r⟩ t +
                if w.a = true ∧ w.b = true then
                  (Z3.wpow w.r * w.lam) *
                    mulCoeff ⟨a1, b1, t.lam, u.r⟩ ⟨false, false, Z3.wpow w.r * w.lam, -w.r⟩ t
                else 0)
          else 0) =
        ∑ a2 : Bool, ∑ b2 : Bool,
          if bitSplit u.a a1 a2 ∧ bitSplit u.b b1 b2 then
            mulXY a1 b1 a2 b2 t.lam t.a t.b +
              (if a2 = true ∧ b2 = true then t.lam * mulXY a1 b1 false false t.lam t.a t.b else 0)
          else 0 := by
      intro a1 b1
      rw [collapse _ t.lam u.r (by
        intro w hw
        by_cases hc : comulCond u ⟨a1, b1, t.lam, u.r⟩ w
        · rw [if_pos hc]
          rcases hw with hne | hne
          · exfalso; apply hne
            have hl := hc.2.2.1; rw [hulam] at hl
            calc
              w.lam = t.lam + (t.lam + w.lam) := by rw [← add_assoc, F4.add_self, zero_add]
              _ = t.lam + 0 := by rw [hl]
              _ = t.lam := add_zero _
          · exact absurd hc.2.2.2.2 hne
        · rw [if_neg hc])]
      refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun b2 _ => ?_
      simp only [comulCond, hulam, F4.add_self, and_self, and_true, mulCoeff, htr,
        add_neg_cancel, Z3.wpowBool_false, one_mul, ite_true]
      split_ifs with h1 h2
      · have hw : Z3.wpowBool (-u.r) a2 * Z3.wpowBool u.r a2 = 1 := by
          rw [← Z3.wpowBool_add, neg_add_cancel, Z3.wpowBool_zero]
        have hwa : Z3.wpowBool (-u.r) a2 * Z3.wpow u.r = 1 := by
          rw [h2.1, Z3.wpowBool_true, Z3.wpow_neg_mul]
        calc
          Z3.wpowBool (-u.r) a2 *
              (Z3.wpowBool u.r a2 * mulXY a1 b1 a2 b2 t.lam t.a t.b +
                Z3.wpow u.r * t.lam * mulXY a1 b1 false false t.lam t.a t.b)
            = (Z3.wpowBool (-u.r) a2 * Z3.wpowBool u.r a2) * mulXY a1 b1 a2 b2 t.lam t.a t.b +
              (Z3.wpowBool (-u.r) a2 * Z3.wpow u.r) * (t.lam * mulXY a1 b1 false false t.lam t.a t.b) := by ring
          _ = mulXY a1 b1 a2 b2 t.lam t.a t.b + t.lam * mulXY a1 b1 false false t.lam t.a t.b := by
              rw [hw, hwa, one_mul, one_mul]
      · have hw : Z3.wpowBool (-u.r) a2 * Z3.wpowBool u.r a2 = 1 := by
          rw [← Z3.wpowBool_add, neg_add_cancel, Z3.wpowBool_zero]
        rw [add_zero, add_zero, ← mul_assoc, hw, one_mul]
      · rfl
    simp_rw [hsub]
    have hcomm :
        (∑ a1 : Bool, ∑ b1 : Bool, ∑ a2 : Bool, ∑ b2 : Bool,
          if bitSplit u.a a1 a2 ∧ bitSplit u.b b1 b2 then
            mulXY a1 b1 a2 b2 t.lam t.a t.b +
              (if a2 = true ∧ b2 = true then t.lam * mulXY a1 b1 false false t.lam t.a t.b else 0)
          else 0) =
        ∑ a1 : Bool, ∑ a2 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
          if bitSplit u.a a1 a2 ∧ bitSplit u.b b1 b2 then
            mulXY a1 b1 a2 b2 t.lam t.a t.b +
              (if a2 = true ∧ b2 = true then t.lam * mulXY a1 b1 false false t.lam t.a t.b else 0)
          else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm, mulXY_antipode_right]
    by_cases h0 : u.a = false ∧ u.b = false ∧ t.a = false ∧ t.b = false
    · rcases h0 with ⟨hua, hub, hta, htb⟩
      simp [hua, hub, hulam, hta, htb, htr]
    · rw [if_neg h0, if_neg]
      intro h; apply h0; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · rw [if_neg (fun h => hcond ⟨h.2.2.1, h.2.2.2.2.2⟩)]
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases hc : comulCond u v w
    · rw [if_pos hc]
      have hzero : ∀ (a' b' : Bool), mulCoeff v ⟨a', b', Z3.wpow w.r * w.lam, -w.r⟩ t = 0 := by
        intro a' b'
        unfold mulCoeff
        rw [if_neg]
        intro hm
        apply hcond
        refine ⟨?_, ?_⟩
        · have hwl : w.lam = v.lam := by
            have := hm.2.1
            dsimp only at this
            rw [hc.2.2.2.1, hc.2.2.2.2] at this
            calc
              w.lam = Z3.wpow (-u.r) * (Z3.wpow u.r * w.lam) := by
                rw [← mul_assoc, Z3.wpow_neg_mul, one_mul]
              _ = Z3.wpow (-u.r) * (Z3.wpow u.r * v.lam) := by rw [this]
              _ = v.lam := by rw [← mul_assoc, Z3.wpow_neg_mul, one_mul]
          rw [← hc.2.2.1, hwl, F4.add_self]
        · have h22 := hm.2.2; dsimp only at h22
          rw [h22, hc.2.2.2.1, hc.2.2.2.2, add_neg_cancel]
      simp [hzero]
    · rw [if_neg hc]

noncomputable instance instHopfAlgebraKH : HopfAlgebra K H :=
  { toBialgebra := instBialgebraKH
    antipode := antipodeH
    mul_antipode_rTensor_comul := antipodeH_left
    mul_antipode_lTensor_comul := antipodeH_right }

/-! ### Section 4: Generators of `H` and generator induction -/

noncomputable def hx : H := ∑ lam : F4, bH ⟨true, false, lam, 0⟩
noncomputable def hy : H := ∑ lam : F4, bH ⟨false, true, lam, 0⟩
noncomputable def he (lam : F4) : H := bH ⟨false, false, lam, 0⟩
noncomputable def hg : H := ∑ lam : F4, bH ⟨false, false, lam, Z3.z1⟩

lemma one_eq_sum_bH : (1 : H) = ∑ lam : F4, bH ⟨false, false, lam, 0⟩ := by
  apply H_ext; intro i
  rw [H_sum_apply]
  change oneH i = _
  unfold oneH
  by_cases h : i.a = false ∧ i.b = false ∧ i.r = 0
  · rw [if_pos h, Finset.sum_eq_single i.lam]
    · have hi : (⟨false, false, i.lam, 0⟩ : Idx) = i := by
        cases i; simp only at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      rw [hi]; simp
    · intro lam _ hlam
      have hne : i ≠ ⟨false, false, lam, 0⟩ := fun heq => hlam (congrArg Idx.lam heq).symm
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun lam _ => ?_
    have hne : i ≠ ⟨false, false, lam, 0⟩ := fun heq => h (by rw [heq]; exact ⟨rfl, rfl, rfl⟩)
    simp [hne]

lemma bH_eq_gen_prod (u : Idx) :
    bH u = (if u.a then hx else 1) * (if u.b then hy else 1) * he u.lam *
      match u.r with
      | Z3.z0 => 1
      | Z3.z1 => hg
      | Z3.z2 => hg * hg := by
  have hx_e : ∀ lam : F4, hx * he lam = bH ⟨true, false, lam, 0⟩ := by
    intro lam
    unfold hx he
    rw [Finset.sum_mul]
    rw [Finset.sum_eq_single lam]
    · rw [bH_mul, Finset.sum_eq_single ⟨true, false, lam, 0⟩]
      · simp [mulCoeff, Z3.wpow_zero, Z3.wpowBool_zero, mulXY]
      · intro w _ hw
        have hmc : mulCoeff ⟨true, false, lam, 0⟩ ⟨false, false, lam, 0⟩ w = 0 := by
          unfold mulCoeff
          split_ifs with h1
          · rw [Z3.wpowBool_zero, one_mul, mulXY_right_one, if_neg]
            intro h2; apply hw; cases w; simp only at h1 h2
            rcases h1 with ⟨rfl, _, hr⟩; rw [zero_add] at hr; subst hr
            rcases h2 with ⟨rfl, rfl⟩; rfl
          · rfl
        simp [hmc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl
      rw [bH_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hmc : mulCoeff ⟨true, false, l, 0⟩ ⟨false, false, lam, 0⟩ w = 0 := by
        simp [mulCoeff, Z3.wpow_zero, hl.symm]
      simp [hmc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hy_e : ∀ lam : F4, hy * he lam = bH ⟨false, true, lam, 0⟩ := by
    intro lam
    unfold hy he
    rw [Finset.sum_mul]
    rw [Finset.sum_eq_single lam]
    · rw [bH_mul, Finset.sum_eq_single ⟨false, true, lam, 0⟩]
      · simp [mulCoeff, Z3.wpow_zero, Z3.wpowBool_zero, mulXY]
      · intro w _ hw
        have hmc : mulCoeff ⟨false, true, lam, 0⟩ ⟨false, false, lam, 0⟩ w = 0 := by
          unfold mulCoeff
          split_ifs with h1
          · rw [Z3.wpowBool_zero, one_mul, mulXY_right_one, if_neg]
            intro h2; apply hw; cases w; simp only at h1 h2
            rcases h1 with ⟨rfl, _, hr⟩; rw [zero_add] at hr; subst hr
            rcases h2 with ⟨rfl, rfl⟩; rfl
          · rfl
        simp [hmc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl
      rw [bH_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hmc : mulCoeff ⟨false, true, l, 0⟩ ⟨false, false, lam, 0⟩ w = 0 := by
        simp [mulCoeff, Z3.wpow_zero, hl.symm]
      simp [hmc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hxy_e : ∀ lam : F4, hx * (hy * he lam) = bH ⟨true, true, lam, 0⟩ := by
    intro lam
    rw [hy_e]
    unfold hx
    rw [Finset.sum_mul]
    rw [Finset.sum_eq_single lam]
    · rw [bH_mul, Finset.sum_eq_single ⟨true, true, lam, 0⟩]
      · simp [mulCoeff, Z3.wpow_zero, Z3.wpowBool_zero, mulXY]
      · intro w _ hw
        have hmc : mulCoeff ⟨true, false, lam, 0⟩ ⟨false, true, lam, 0⟩ w = 0 := by
          unfold mulCoeff
          split_ifs with h1
          · cases ha : w.a <;> cases hb : w.b
            · rfl
            · rfl
            · rfl
            · exfalso; apply hw; cases w; simp only at h1 ha hb
              subst ha; subst hb; rcases h1 with ⟨rfl, _, hr⟩; rw [zero_add] at hr; subst hr; rfl
          · rfl
        simp [hmc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl
      rw [bH_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hmc : mulCoeff ⟨true, false, l, 0⟩ ⟨false, true, lam, 0⟩ w = 0 := by
        simp [mulCoeff, Z3.wpow_zero, hl.symm]
      simp [hmc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul_g : ∀ (a b : Bool) (lam : F4) (r : Z3),
      bH ⟨a, b, lam, r⟩ * hg = bH ⟨a, b, lam, r + Z3.z1⟩ := by
    intro a b lam r
    unfold hg
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single (Z3.wpow r * lam)]
    · rw [bH_mul, Finset.sum_eq_single ⟨a, b, lam, r + Z3.z1⟩]
      · simp [mulCoeff, Z3.wpowBool_false, mulXY_right_one]
      · intro w _ hw
        have hmc : mulCoeff ⟨a, b, lam, r⟩ ⟨false, false, Z3.wpow r * lam, Z3.z1⟩ w = 0 := by
          unfold mulCoeff
          split_ifs with h1
          · rw [Z3.wpowBool_false, one_mul, mulXY_right_one, if_neg]
            intro h2; apply hw; cases w; simp only at h1 h2
            rcases h1 with ⟨rfl, _, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
          · rfl
        simp [hmc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl
      rw [bH_mul]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hmc : mulCoeff ⟨a, b, lam, r⟩ ⟨false, false, l, Z3.z1⟩ w = 0 := by
        simp [mulCoeff, hl]
      simp [hmc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbase :
      (if u.a then hx else 1) * (if u.b then hy else 1) * he u.lam =
        bH ⟨u.a, u.b, u.lam, 0⟩ := by
    cases ha : u.a <;> cases hb : u.b
    · simp [he]
    · simp [hy_e]
    · simp [hx_e]
    · simp [mul_assoc, hxy_e]
  rw [hbase]
  cases hr : u.r
  · rw [mul_one]; cases u; simp only at hr; subst hr; rfl
  · rw [hmul_g]; cases u; simp only at hr; subst hr; rfl
  · rw [← mul_assoc, hmul_g, hmul_g]
    cases u; simp only at hr; subst hr; rfl

lemma isHom_of_gens {A B : S_mo_497679.Rep K H} (f : A.V →ₗ[K] B.V)
    (hx_h : ∀ v, f (A.ρ hx v) = B.ρ hx (f v))
    (hy_h : ∀ v, f (A.ρ hy v) = B.ρ hy (f v))
    (he_h : ∀ lam v, f (A.ρ (he lam) v) = B.ρ (he lam) (f v))
    (hg_h : ∀ v, f (A.ρ hg v) = B.ρ hg (f v)) :
    S_mo_497679.Rep.IsHom f := by
  have hmul : ∀ h1 h2 : H, (∀ v, f (A.ρ h1 v) = B.ρ h1 (f v)) →
      (∀ v, f (A.ρ h2 v) = B.ρ h2 (f v)) →
      ∀ v, f (A.ρ (h1 * h2) v) = B.ρ (h1 * h2) (f v) := by
    intro h1 h2 H1 H2 v
    simp [map_mul, H1, H2]
  have h1 : ∀ v, f (A.ρ 1 v) = B.ρ 1 (f v) := by intro v; simp
  have hb : ∀ u : Idx, ∀ v, f (A.ρ (bH u) v) = B.ρ (bH u) (f v) := by
    intro u
    rw [bH_eq_gen_prod u]
    refine hmul _ _ (hmul _ _ (hmul _ _ ?_ ?_) (he_h u.lam)) ?_
    · cases u.a <;> [exact h1; exact hx_h]
    · cases u.b <;> [exact h1; exact hy_h]
    · cases u.r
      · exact h1
      · exact hg_h
      · exact hmul _ _ hg_h hg_h
  intro h v
  rw [eq_sum_bH h, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [hb u v]

/-! ### Section 5: The 6-dimensional simple representation `V` -/

abbrev VSpace : Type := Z3 × Bool → K

/-- Action of a basis element `u : Idx` on `v : VSpace`. -/
noncomputable def rhoVBasis (u : Idx) (v : VSpace) : VSpace :=
  fun p =>
    if u.lam = Z3.wpow p.1 then
      match u.a, u.b, p.2 with
      | false, false, s => v (p.1 + u.r, s)
      | true, false, false => ι (Z3.wpow p.1) * v (p.1 + u.r, true)
      | false, true, true => v (p.1 + u.r, false)
      | true, true, false => ι (Z3.wpow p.1) * v (p.1 + u.r, false)
      | _, _, _ => 0
    else 0

noncomputable def rhoVLin (h : H) : Module.End K VSpace where
  toFun v := fun p => ∑ u : Idx, h u * rhoVBasis u v p
  map_add' v1 v2 := by
    ext p
    have hadd : ∀ u : Idx, rhoVBasis u (v1 + v2) p = rhoVBasis u v1 p + rhoVBasis u v2 p := by
      intro u; unfold rhoVBasis
      split_ifs
      · cases u.a <;> cases u.b <;> cases p.2 <;> simp [mul_add]
      · simp
    simp_rw [hadd, mul_add, Finset.sum_add_distrib]
    rfl
  map_smul' c v := by
    ext p
    have hsmul : ∀ u : Idx, rhoVBasis u (c • v) p = c * rhoVBasis u v p := by
      intro u; unfold rhoVBasis
      split_ifs
      · cases u.a <;> cases u.b <;> cases p.2 <;> simp [mul_left_comm]
      · simp
    simp_rw [hsmul]
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring

lemma rhoVLin_bH (u : Idx) (v : VSpace) : rhoVLin (bH u) v = rhoVBasis u v := by
  ext p
  unfold rhoVLin bH
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hu'; simp [hu']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma rhoVBasis_mul (u v : Idx) (x : VSpace) :
    rhoVLin (bH u * bH v) x = rhoVBasis u (rhoVBasis v x) := by
  ext p
  rw [bH_mul]
  change (∑ w : Idx, (∑ w' : Idx, ι (mulCoeff u v w') • bH w') w * rhoVBasis w x p) = _
  simp only [H_sum_apply, H_smul_apply, bH_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases hcond : u.lam = Z3.wpow p.1 ∧ v.lam = Z3.wpow u.r * u.lam
  · rcases hcond with ⟨hul, hvl⟩
    have hvl' : v.lam = Z3.wpow (p.1 + u.r) := by
      rw [hvl, hul, Z3.wpow_add, mul_comm]
    have hlhs :
        (∑ w : Idx, ι (mulCoeff u v w) * rhoVBasis w x p) =
        ∑ wa : Bool, ∑ wb : Bool,
          ι (Z3.wpowBool u.r v.a * mulXY u.a u.b v.a v.b (Z3.wpow p.1) wa wb) *
            rhoVBasis ⟨wa, wb, Z3.wpow p.1, u.r + v.r⟩ x p := by
      rw [sum_idx]
      refine Finset.sum_congr rfl fun wa _ => Finset.sum_congr rfl fun wb _ => ?_
      rw [Finset.sum_eq_single (Z3.wpow p.1)]
      · rw [Finset.sum_eq_single (u.r + v.r)]
        · simp [mulCoeff, hul, hvl]
        · intro wr _ hwr; simp [mulCoeff, hwr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro wl _ hwl
        refine Finset.sum_eq_zero fun wr _ => ?_
        simp [mulCoeff, hul, hwl]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs]
    unfold rhoVBasis
    simp only [hul, hvl', ite_true, ← add_assoc]
    have h2K : (2 : K) = 0 := by rw [← one_add_one_eq_two, K_add_self]
    cases u.a <;> cases u.b <;> cases v.a <;> cases v.b <;> cases p.2 <;>
      simp only [Fintype.sum_bool, mulXY, Z3.wpowBool, Z3.wpow_add, map_mul, map_one, map_zero,
        ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, and_true,
        and_false, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add] <;>
      first | (ring_nf; done) | (ring_nf; simp [h2K])
  · have hL0 : (∑ w : Idx, ι (mulCoeff u v w) * rhoVBasis w x p) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases h1 : w.lam = Z3.wpow p.1
      · have hmc : mulCoeff u v w = 0 := by
          unfold mulCoeff; rw [if_neg]; intro h2
          exact hcond ⟨h2.1.symm.trans h1, h2.2.1⟩
        simp [hmc]
      · simp [rhoVBasis, h1]
    have hR0 : rhoVBasis u (rhoVBasis v x) p = 0 := by
      unfold rhoVBasis
      by_cases h1 : u.lam = Z3.wpow p.1
      · have h2 : v.lam ≠ Z3.wpow (p.1 + u.r) := by
          intro heq; apply hcond
          refine ⟨h1, ?_⟩
          rw [heq, h1, Z3.wpow_add, mul_comm]
        simp only [h1, h2, ite_true, ite_false]
        cases u.a <;> cases u.b <;> cases p.2 <;> simp
      · simp [h1]
    rw [hL0, hR0]

noncomputable def rhoV : H →ₐ[K] Module.End K VSpace where
  toFun := rhoVLin
  map_one' := by
    apply LinearMap.ext; intro v; ext p
    change (∑ u : Idx, oneH u * rhoVBasis u v p) = v p
    rw [Finset.sum_eq_single ⟨false, false, Z3.wpow p.1, 0⟩]
    · simp [oneH, rhoVBasis]
    · intro u _ hu
      by_cases h1 : u.a = false ∧ u.b = false ∧ u.r = 0
      · have hlam : u.lam ≠ Z3.wpow p.1 := fun heq => hu (by
          cases u; rcases h1 with ⟨rfl, rfl, rfl⟩; simp only at heq; subst heq; rfl)
        simp [rhoVBasis, hlam]
      · simp [oneH, h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_mul' x y := by
    have hadd : ∀ a b : H, rhoVLin (a + b) = rhoVLin a + rhoVLin b := by
      intro a b; apply LinearMap.ext; intro v; ext p
      simp [rhoVLin, H_add_apply, add_mul, Finset.sum_add_distrib]
    have hsmul : ∀ (c : K) (a : H), rhoVLin (c • a) = c • rhoVLin a := by
      intro c a; apply LinearMap.ext; intro v; ext p
      simp [rhoVLin, H_smul_apply, mul_assoc, Finset.mul_sum]
    let L : H →ₗ[K] Module.End K VSpace :=
      { toFun := rhoVLin, map_add' := hadd, map_smul' := hsmul }
    have h1 : ∀ u : Idx, L.comp (LinearMap.mulLeft K (bH u)) =
        (LinearMap.mulLeft K (L (bH u))).comp L := fun u =>
      linearMap_ext_bH fun v => by
        apply LinearMap.ext; intro w
        change rhoVLin (bH u * bH v) w = rhoVLin (bH u) (rhoVLin (bH v) w)
        rw [rhoVBasis_mul, rhoVLin_bH, rhoVLin_bH]
    have h2 : L.comp (LinearMap.mulRight K y) = (LinearMap.mulRight K (L y)).comp L :=
      linearMap_ext_bH fun u => LinearMap.congr_fun (h1 u) y
    exact LinearMap.congr_fun h2 x
  map_zero' := by apply LinearMap.ext; intro v; ext p; simp [rhoVLin]
  map_add' x y := by
    apply LinearMap.ext; intro v; ext p
    simp [rhoVLin, H_add_apply, add_mul, Finset.sum_add_distrib]
  commutes' c := by
    apply LinearMap.ext; intro v; ext p
    change (∑ u : Idx, (c • oneH) u * rhoVBasis u v p) = c * v p
    rw [Finset.sum_eq_single ⟨false, false, Z3.wpow p.1, 0⟩]
    · simp [oneH, rhoVBasis]
    · intro u _ hu
      by_cases h1 : u.a = false ∧ u.b = false ∧ u.r = 0
      · have hlam : u.lam ≠ Z3.wpow p.1 := fun heq => hu (by
          cases u; rcases h1 with ⟨rfl, rfl, rfl⟩; simp only at heq; subst heq; rfl)
        simp [rhoVBasis, hlam]
      · simp [oneH, h1]
    · intro h; exact absurd (Finset.mem_univ _) h

noncomputable abbrev VRep : S_mo_497679.Rep K H where
  V := VSpace
  ρ := rhoV

lemma VRep_isSimple : VRep.IsSimple := by
  refine ⟨⟨Pi.single (Z3.z0, false) 1, 0, fun h => by
    have h1 := congrFun h (Z3.z0, false)
    change (1 : K) = 0 at h1
    exact one_ne_zero h1⟩, ?_⟩
  intro S hS
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ v ∈ S, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (eq_bot_iff.mpr fun v hv => h v hv)
    rcases hex with ⟨v, hvS, hv0⟩
    have hexp : ∃ p0 : Z3 × Bool, v p0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    rcases hexp with ⟨⟨r0, s0⟩, hvr0⟩
    -- Step 1: Pi.single (r0, false) 1 ∈ S
    have hsingle0 : Pi.single (r0, false) (1 : K) ∈ S := by
      cases s0 with
      | false =>
        have hmem := hS (bH ⟨true, true, Z3.wpow r0, 0⟩) v hvS
        have heq : VRep.ρ (bH ⟨true, true, Z3.wpow r0, 0⟩) v =
            (ι (Z3.wpow r0) * v (r0, false)) • Pi.single (r0, false) 1 := by
          funext ⟨r, s⟩
          change rhoVLin (bH ⟨true, true, Z3.wpow r0, 0⟩) (v : VSpace) (r, s) = _
          rw [rhoVLin_bH]
          unfold rhoVBasis
          by_cases hr : r = r0
          · subst hr
            cases s <;> simp
          · have hne : Z3.wpow r0 ≠ Z3.wpow r := fun h => hr (Z3.wpow_injective h).symm
            simp [hne, hr]
        rw [heq] at hmem
        have hne : ι (Z3.wpow r0) * v (r0, false) ≠ 0 :=
          mul_ne_zero (ι_ne_zero (Z3.wpow_ne_zero r0)) hvr0
        have hmem' := S.smul_mem (ι (Z3.wpow r0) * v (r0, false))⁻¹ hmem
        have hcancel : (ι (Z3.wpow r0) * v (r0, false))⁻¹ •
            ((ι (Z3.wpow r0) * v (r0, false)) • (Pi.single (r0, false) 1 : VRep.V)) =
            Pi.single (r0, false) 1 := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [hcancel] at hmem'
        exact hmem'
      | true =>
        have hmem := hS (bH ⟨true, false, Z3.wpow r0, 0⟩) v hvS
        have heq : VRep.ρ (bH ⟨true, false, Z3.wpow r0, 0⟩) v =
            (ι (Z3.wpow r0) * v (r0, true)) • Pi.single (r0, false) 1 := by
          funext ⟨r, s⟩
          change rhoVLin (bH ⟨true, false, Z3.wpow r0, 0⟩) (v : VSpace) (r, s) = _
          rw [rhoVLin_bH]
          unfold rhoVBasis
          by_cases hr : r = r0
          · subst hr
            cases s <;> simp
          · have hne : Z3.wpow r0 ≠ Z3.wpow r := fun h => hr (Z3.wpow_injective h).symm
            simp [hne, hr]
        rw [heq] at hmem
        have hne : ι (Z3.wpow r0) * v (r0, true) ≠ 0 :=
          mul_ne_zero (ι_ne_zero (Z3.wpow_ne_zero r0)) hvr0
        have hmem' := S.smul_mem (ι (Z3.wpow r0) * v (r0, true))⁻¹ hmem
        have hcancel : (ι (Z3.wpow r0) * v (r0, true))⁻¹ •
            ((ι (Z3.wpow r0) * v (r0, true)) • (Pi.single (r0, false) 1 : VRep.V)) =
            Pi.single (r0, false) 1 := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [hcancel] at hmem'
        exact hmem'
    -- Step 2: Pi.single (r, false) 1 ∈ S for all r
    have hsingleF : ∀ r : Z3, Pi.single (r, false) (1 : K) ∈ S := by
      intro r
      have hmem := hS (bH ⟨false, false, Z3.wpow r, r0 - r⟩) _ hsingle0
      have heq : VRep.ρ (bH ⟨false, false, Z3.wpow r, r0 - r⟩) (Pi.single (r0, false) 1) =
          Pi.single (r, false) 1 := by
        funext ⟨r', s'⟩
        change rhoVLin (bH ⟨false, false, Z3.wpow r, r0 - r⟩) _ (r', s') = _
        rw [rhoVLin_bH]
        unfold rhoVBasis
        by_cases hr : r' = r
        · subst hr
          cases s' <;> simp
        · have hne : Z3.wpow r ≠ Z3.wpow r' := fun h => hr (Z3.wpow_injective h).symm
          simp [hne, hr]
      rwa [heq] at hmem
    -- Step 3: Pi.single (r, true) 1 ∈ S for all r
    have hsingleT : ∀ r : Z3, Pi.single (r, true) (1 : K) ∈ S := by
      intro r
      have hmem := hS (bH ⟨false, true, Z3.wpow r, 0⟩) _ (hsingleF r)
      have heq : VRep.ρ (bH ⟨false, true, Z3.wpow r, 0⟩) (Pi.single (r, false) 1) =
          Pi.single (r, true) 1 := by
        funext ⟨r', s'⟩
        change rhoVLin (bH ⟨false, true, Z3.wpow r, 0⟩) _ (r', s') = _
        rw [rhoVLin_bH]
        unfold rhoVBasis
        by_cases hr : r' = r
        · subst hr
          cases s' <;> simp
        · have hne : Z3.wpow r ≠ Z3.wpow r' := fun h => hr (Z3.wpow_injective h).symm
          simp [hne, hr]
      rwa [heq] at hmem
    -- Step 4: S = ⊤
    rw [eq_top_iff]
    intro x _
    have hx_eq : x = ∑ p : Z3 × Bool, x p • Pi.single p 1 := by
      funext q
      rw [Finset.sum_apply, Finset.sum_eq_single q]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hx_eq]
    refine S.sum_mem fun p _ => S.smul_mem (x p) ?_
    rcases p with ⟨r, s⟩
    cases s
    · exact hsingleF r
    · exact hsingleT r

/-! ### Section 6: Generator actions on `V`, `V*`, and `W = V ⊗ V*` -/

lemma VRep_hx (v : VSpace) (p : Z3 × Bool) :
    VRep.ρ hx v p = if p.2 = false then ι (Z3.wpow p.1) * v (p.1, true) else 0 := by
  change rhoVLin hx v p = _
  unfold hx
  have hsum : rhoVLin (∑ lam : F4, bH ⟨true, false, lam, 0⟩) v p =
      ∑ lam : F4, rhoVLin (bH ⟨true, false, lam, 0⟩) v p := by
    change (∑ u : Idx, (∑ lam : F4, bH ⟨true, false, lam, 0⟩) u * rhoVBasis u v p) = _
    simp_rw [H_sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  rw [hsum, Finset.sum_eq_single (Z3.wpow p.1)]
  · rw [rhoVLin_bH]; unfold rhoVBasis; cases p.2 <;> simp
  · intro lam _ hlam; rw [rhoVLin_bH]; simp [rhoVBasis, hlam]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma VRep_hy (v : VSpace) (p : Z3 × Bool) :
    VRep.ρ hy v p = if p.2 = true then v (p.1, false) else 0 := by
  change rhoVLin hy v p = _
  unfold hy
  have hsum : rhoVLin (∑ lam : F4, bH ⟨false, true, lam, 0⟩) v p =
      ∑ lam : F4, rhoVLin (bH ⟨false, true, lam, 0⟩) v p := by
    change (∑ u : Idx, (∑ lam : F4, bH ⟨false, true, lam, 0⟩) u * rhoVBasis u v p) = _
    simp_rw [H_sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  rw [hsum, Finset.sum_eq_single (Z3.wpow p.1)]
  · rw [rhoVLin_bH]; unfold rhoVBasis; cases p.2 <;> simp
  · intro lam _ hlam; rw [rhoVLin_bH]; simp [rhoVBasis, hlam]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma VRep_he (lam : F4) (v : VSpace) (p : Z3 × Bool) :
    VRep.ρ (he lam) v p = if lam = Z3.wpow p.1 then v p else 0 := by
  change rhoVLin (bH ⟨false, false, lam, 0⟩) v p = _
  rw [rhoVLin_bH]; unfold rhoVBasis; simp

lemma VRep_hg (v : VSpace) (p : Z3 × Bool) :
    VRep.ρ hg v p = v (p.1 + Z3.z1, p.2) := by
  change rhoVLin hg v p = _
  unfold hg
  have hsum : rhoVLin (∑ lam : F4, bH ⟨false, false, lam, Z3.z1⟩) v p =
      ∑ lam : F4, rhoVLin (bH ⟨false, false, lam, Z3.z1⟩) v p := by
    change (∑ u : Idx, (∑ lam : F4, bH ⟨false, false, lam, Z3.z1⟩) u * rhoVBasis u v p) = _
    simp_rw [H_sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  rw [hsum, Finset.sum_eq_single (Z3.wpow p.1)]
  · rw [rhoVLin_bH]; unfold rhoVBasis; simp
  · intro lam _ hlam; rw [rhoVLin_bH]; simp [rhoVBasis, hlam]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma comul_hx : Coalgebra.comul (R := K) hx = hx ⊗ₜ[K] 1 + 1 ⊗ₜ[K] hx := by
  change comulH hx = _
  unfold hx
  rw [map_sum, one_eq_sum_bH, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  simp_rw [TensorProduct.tmul_sum, TensorProduct.sum_tmul, comulH_bH]
  have h1 :
      (∑ lam : F4, ∑ v : Idx, ∑ w : Idx,
        if comulCond ⟨true, false, lam, 0⟩ v w then bH v ⊗ₜ[K] bH w else 0) =
      ∑ lam : F4, ∑ mu : F4,
        (bH ⟨true, false, mu, 0⟩ ⊗ₜ[K] bH ⟨false, false, lam + mu, 0⟩ +
         bH ⟨false, false, mu, 0⟩ ⊗ₜ[K] bH ⟨true, false, lam + mu, 0⟩) := by
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [sum_idx (f := fun v => ∑ w : Idx,
      if comulCond ⟨true, false, lam, 0⟩ v w then bH v ⊗ₜ[K] bH w else 0)]
    simp only [Fintype.sum_bool]
    have hb_kill : ∀ (va : Bool) (vl : F4) (vr : Z3),
        (∑ w : Idx, if comulCond ⟨true, false, lam, 0⟩ ⟨va, true, vl, vr⟩ w then
          bH ⟨va, true, vl, vr⟩ ⊗ₜ[K] bH w else 0) = 0 := by
      intro va vl vr
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg]; intro hc; exact Bool.noConfusion hc.2.1.1
    simp only [hb_kill, Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun mu _ => ?_
    have hr_kill : ∀ (va : Bool) (r : Z3), r ≠ 0 →
        (∑ w : Idx, if comulCond ⟨true, false, lam, 0⟩ ⟨va, false, mu, r⟩ w then
          bH ⟨va, false, mu, r⟩ ⊗ₜ[K] bH w else 0) = 0 := by
      intro va r hr
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg]; intro hc; exact hr hc.2.2.2.1
    rw [Finset.sum_eq_single (0 : Z3) (fun r _ hr => hr_kill true r hr) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (0 : Z3) (fun r _ hr => hr_kill false r hr) (fun h => absurd (Finset.mem_univ _) h)]
    congr 1
    · rw [Finset.sum_eq_single ⟨false, false, lam + mu, 0⟩]
      · have hc : comulCond ⟨true, false, lam, 0⟩ ⟨true, false, mu, 0⟩ ⟨false, false, lam + mu, 0⟩ := by
          refine ⟨Or.inl ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
          rw [add_comm lam mu, ← add_assoc, F4.add_self, zero_add]
        rw [if_pos hc]
      · intro w _ hw; rw [if_neg]; intro hc; apply hw
        rcases w with ⟨wa, wb, wl, wr⟩; rcases hc with ⟨ha, hb, hlam, _, hr⟩
        simp only [bitSplit] at ha hb hlam hr
        rcases ha with ⟨_, rfl⟩ | ⟨h0, _⟩
        · rcases hb with ⟨_, rfl⟩; subst hr
          have hwl : wl = lam + mu := by
            calc wl = (mu + wl) + mu := by rw [add_comm mu, add_assoc, F4.add_self, add_zero]
              _ = lam + mu := by rw [hlam]
          subst hwl; rfl
        · exact Bool.noConfusion h0
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single ⟨true, false, lam + mu, 0⟩]
      · have hc : comulCond ⟨true, false, lam, 0⟩ ⟨false, false, mu, 0⟩ ⟨true, false, lam + mu, 0⟩ := by
          refine ⟨Or.inr ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
          rw [add_comm lam mu, ← add_assoc, F4.add_self, zero_add]
        rw [if_pos hc]
      · intro w _ hw; rw [if_neg]; intro hc; apply hw
        rcases w with ⟨wa, wb, wl, wr⟩; rcases hc with ⟨ha, hb, hlam, _, hr⟩
        simp only [bitSplit] at ha hb hlam hr
        rcases ha with ⟨h0, _⟩ | ⟨_, rfl⟩
        · exact Bool.noConfusion h0
        · rcases hb with ⟨_, rfl⟩; subst hr
          have hwl : wl = lam + mu := by
            calc wl = (mu + wl) + mu := by rw [add_comm mu, add_assoc, F4.add_self, add_zero]
              _ = lam + mu := by rw [hlam]
          subst hwl; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  simp_rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mu _ => Fintype.sum_equiv (Equiv.addRight mu) _ _ (fun _ => rfl)
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mu _ => Fintype.sum_equiv (Equiv.addRight mu) _ _ (fun _ => rfl)

lemma comul_hy : Coalgebra.comul (R := K) hy = hy ⊗ₜ[K] 1 + 1 ⊗ₜ[K] hy := by
  change comulH hy = _
  unfold hy
  rw [map_sum, one_eq_sum_bH, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  simp_rw [TensorProduct.tmul_sum, TensorProduct.sum_tmul, comulH_bH]
  have h1 :
      (∑ lam : F4, ∑ v : Idx, ∑ w : Idx,
        if comulCond ⟨false, true, lam, 0⟩ v w then bH v ⊗ₜ[K] bH w else 0) =
      ∑ lam : F4, ∑ mu : F4,
        (bH ⟨false, true, mu, 0⟩ ⊗ₜ[K] bH ⟨false, false, lam + mu, 0⟩ +
         bH ⟨false, false, mu, 0⟩ ⊗ₜ[K] bH ⟨false, true, lam + mu, 0⟩) := by
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [sum_idx (f := fun v => ∑ w : Idx,
      if comulCond ⟨false, true, lam, 0⟩ v w then bH v ⊗ₜ[K] bH w else 0)]
    simp only [Fintype.sum_bool]
    have ha_kill : ∀ (vb : Bool) (vl : F4) (vr : Z3),
        (∑ w : Idx, if comulCond ⟨false, true, lam, 0⟩ ⟨true, vb, vl, vr⟩ w then
          bH ⟨true, vb, vl, vr⟩ ⊗ₜ[K] bH w else 0) = 0 := by
      intro vb vl vr
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg]; intro hc; exact Bool.noConfusion hc.1.1
    simp only [ha_kill, Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun mu _ => ?_
    have hr_kill : ∀ (vb : Bool) (r : Z3), r ≠ 0 →
        (∑ w : Idx, if comulCond ⟨false, true, lam, 0⟩ ⟨false, vb, mu, r⟩ w then
          bH ⟨false, vb, mu, r⟩ ⊗ₜ[K] bH w else 0) = 0 := by
      intro vb r hr
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg]; intro hc; exact hr hc.2.2.2.1
    rw [Finset.sum_eq_single (0 : Z3) (fun r _ hr => hr_kill true r hr) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (0 : Z3) (fun r _ hr => hr_kill false r hr) (fun h => absurd (Finset.mem_univ _) h)]
    congr 1
    · rw [Finset.sum_eq_single ⟨false, false, lam + mu, 0⟩]
      · have hc : comulCond ⟨false, true, lam, 0⟩ ⟨false, true, mu, 0⟩ ⟨false, false, lam + mu, 0⟩ := by
          refine ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
          rw [add_comm lam mu, ← add_assoc, F4.add_self, zero_add]
        rw [if_pos hc]
      · intro w _ hw; rw [if_neg]; intro hc; apply hw
        rcases w with ⟨wa, wb, wl, wr⟩; rcases hc with ⟨ha, hb, hlam, _, hr⟩
        simp only [bitSplit] at ha hb hlam hr
        rcases ha with ⟨_, rfl⟩
        rcases hb with ⟨_, rfl⟩ | ⟨h0, _⟩
        · subst hr
          have hwl : wl = lam + mu := by
            calc wl = (mu + wl) + mu := by rw [add_comm mu, add_assoc, F4.add_self, add_zero]
              _ = lam + mu := by rw [hlam]
          subst hwl; rfl
        · exact Bool.noConfusion h0
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single ⟨false, true, lam + mu, 0⟩]
      · have hc : comulCond ⟨false, true, lam, 0⟩ ⟨false, false, mu, 0⟩ ⟨false, true, lam + mu, 0⟩ := by
          refine ⟨⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
          rw [add_comm lam mu, ← add_assoc, F4.add_self, zero_add]
        rw [if_pos hc]
      · intro w _ hw; rw [if_neg]; intro hc; apply hw
        rcases w with ⟨wa, wb, wl, wr⟩; rcases hc with ⟨ha, hb, hlam, _, hr⟩
        simp only [bitSplit] at ha hb hlam hr
        rcases ha with ⟨_, rfl⟩
        rcases hb with ⟨h0, _⟩ | ⟨_, rfl⟩
        · exact Bool.noConfusion h0
        · subst hr
          have hwl : wl = lam + mu := by
            calc wl = (mu + wl) + mu := by rw [add_comm mu, add_assoc, F4.add_self, add_zero]
              _ = lam + mu := by rw [hlam]
          subst hwl; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  simp_rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mu _ => Fintype.sum_equiv (Equiv.addRight mu) _ _ (fun _ => rfl)
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mu _ => Fintype.sum_equiv (Equiv.addRight mu) _ _ (fun _ => rfl)

lemma comul_he (lam : F4) :
    Coalgebra.comul (R := K) (he lam) = ∑ mu : F4, he mu ⊗ₜ[K] he (lam + mu) := by
  change comulH (bH ⟨false, false, lam, 0⟩) = _
  rw [comulH_bH, sum_idx]
  simp only [Fintype.sum_bool]
  have hkill : ∀ (va vb : Bool) (vl : F4) (vr : Z3), (va = true ∨ vb = true ∨ vr ≠ 0) →
      (∑ w : Idx, if comulCond ⟨false, false, lam, 0⟩ ⟨va, vb, vl, vr⟩ w then
        bH ⟨va, vb, vl, vr⟩ ⊗ₜ[K] bH w else 0) = 0 := by
    intro va vb vl vr hbad
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [if_neg]; intro hc
    rcases hbad with rfl | rfl | hne
    · exact Bool.noConfusion hc.1.1
    · exact Bool.noConfusion hc.2.1.1
    · exact hne hc.2.2.2.1
  simp only [hkill true true _ _ (Or.inl rfl), hkill true false _ _ (Or.inl rfl),
    hkill false true _ _ (Or.inr (Or.inl rfl)), Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [Finset.sum_eq_single (0 : Z3) (fun r _ hr => hkill false false mu r (Or.inr (Or.inr hr)))
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single ⟨false, false, lam + mu, 0⟩]
  · have hc : comulCond ⟨false, false, lam, 0⟩ ⟨false, false, mu, 0⟩ ⟨false, false, lam + mu, 0⟩ := by
      refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
      rw [add_comm lam mu, ← add_assoc, F4.add_self, zero_add]
    rw [if_pos hc]; rfl
  · intro w _ hw; rw [if_neg]; intro hc; apply hw
    rcases w with ⟨wa, wb, wl, wr⟩; rcases hc with ⟨ha, hb, hlam, _, hr⟩
    simp only [bitSplit] at ha hb hlam hr
    rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩; subst hr
    have hwl : wl = lam + mu := by
      calc wl = (mu + wl) + mu := by rw [add_comm mu, add_assoc, F4.add_self, add_zero]
        _ = lam + mu := by rw [hlam]
    subst hwl; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma comul_hg : Coalgebra.comul (R := K) hg = hg ⊗ₜ[K] hg := by
  change comulH hg = _
  unfold hg
  rw [map_sum, TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum, comulH_bH]
  have h1 :
      (∑ lam : F4, ∑ v : Idx, ∑ w : Idx,
        if comulCond ⟨false, false, lam, Z3.z1⟩ v w then bH v ⊗ₜ[K] bH w else 0) =
      ∑ lam : F4, ∑ mu : F4,
        bH ⟨false, false, mu, Z3.z1⟩ ⊗ₜ[K] bH ⟨false, false, lam + mu, Z3.z1⟩ := by
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [sum_idx (f := fun v => ∑ w : Idx,
      if comulCond ⟨false, false, lam, Z3.z1⟩ v w then bH v ⊗ₜ[K] bH w else 0)]
    simp only [Fintype.sum_bool]
    have hkill : ∀ (va vb : Bool) (vl : F4) (vr : Z3), (va = true ∨ vb = true ∨ vr ≠ Z3.z1) →
        (∑ w : Idx, if comulCond ⟨false, false, lam, Z3.z1⟩ ⟨va, vb, vl, vr⟩ w then
          bH ⟨va, vb, vl, vr⟩ ⊗ₜ[K] bH w else 0) = 0 := by
      intro va vb vl vr hbad
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg]; intro hc
      rcases hbad with rfl | rfl | hne
      · exact Bool.noConfusion hc.1.1
      · exact Bool.noConfusion hc.2.1.1
      · exact hne hc.2.2.2.1
    simp only [hkill true true _ _ (Or.inl rfl), hkill true false _ _ (Or.inl rfl),
      hkill false true _ _ (Or.inr (Or.inl rfl)), Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun mu _ => ?_
    rw [Finset.sum_eq_single Z3.z1 (fun r _ hr => hkill false false mu r (Or.inr (Or.inr hr)))
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single ⟨false, false, lam + mu, Z3.z1⟩]
    · have hc : comulCond ⟨false, false, lam, Z3.z1⟩ ⟨false, false, mu, Z3.z1⟩
          ⟨false, false, lam + mu, Z3.z1⟩ := by
        refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
        rw [add_comm lam mu, ← add_assoc, F4.add_self, zero_add]
      rw [if_pos hc]
    · intro w _ hw; rw [if_neg]; intro hc; apply hw
      rcases w with ⟨wa, wb, wl, wr⟩; rcases hc with ⟨ha, hb, hlam, _, hr⟩
      simp only [bitSplit] at ha hb hlam hr
      rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩; subst hr
      have hwl : wl = lam + mu := by
        calc wl = (mu + wl) + mu := by rw [add_comm mu, add_assoc, F4.add_self, add_zero]
          _ = lam + mu := by rw [hlam]
      subst hwl; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun mu _ => Fintype.sum_equiv (Equiv.addRight mu) _ _ (fun _ => rfl)

lemma antipode_hx : HopfAlgebra.antipode K hx = hx := by
  change antipodeH hx = hx
  unfold hx
  rw [map_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [antipodeH_bH]
  simp [Z3.wpow_zero, Z3.wpowBool_zero]

lemma antipode_hy : HopfAlgebra.antipode K hy = hy := by
  change antipodeH hy = hy
  unfold hy
  rw [map_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [antipodeH_bH]
  simp [Z3.wpow_zero, Z3.wpowBool_zero]

lemma antipode_he (lam : F4) : HopfAlgebra.antipode K (he lam) = he lam := by
  change antipodeH (bH ⟨false, false, lam, 0⟩) = bH ⟨false, false, lam, 0⟩
  rw [antipodeH_bH]
  simp [Z3.wpow_zero, Z3.wpowBool_zero]

lemma antipode_hg : HopfAlgebra.antipode K hg = ∑ lam : F4, bH ⟨false, false, lam, Z3.z2⟩ := by
  change antipodeH hg = _
  unfold hg
  rw [map_sum]
  have hterm : ∀ lam : F4, antipodeH (bH ⟨false, false, lam, Z3.z1⟩) =
      bH ⟨false, false, Z3.wpow Z3.z1 * lam, Z3.z2⟩ := by
    intro lam
    rw [antipodeH_bH]
    simp [Z3.wpowBool_false]
    rfl
  simp_rw [hterm]
  let e : F4 ≃ F4 :=
    { toFun := fun lam => Z3.wpow Z3.z1 * lam
      invFun := fun lam => Z3.wpow Z3.z2 * lam
      left_inv := fun lam => by dsimp only; rw [← mul_assoc]; cases lam <;> rfl
      right_inv := fun lam => by dsimp only; rw [← mul_assoc]; cases lam <;> rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma VRep_antipode_hg (v : VSpace) (p : Z3 × Bool) :
    VRep.ρ (HopfAlgebra.antipode K hg) v p = v (p.1 + Z3.z2, p.2) := by
  rw [antipode_hg]
  change rhoVLin (∑ lam : F4, bH ⟨false, false, lam, Z3.z2⟩) v p = _
  have hsum : rhoVLin (∑ lam : F4, bH ⟨false, false, lam, Z3.z2⟩) v p =
      ∑ lam : F4, rhoVLin (bH ⟨false, false, lam, Z3.z2⟩) v p := by
    change (∑ u : Idx, (∑ lam : F4, bH ⟨false, false, lam, Z3.z2⟩) u * rhoVBasis u v p) = _
    simp_rw [H_sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  rw [hsum, Finset.sum_eq_single (Z3.wpow p.1)]
  · rw [rhoVLin_bH]; unfold rhoVBasis; simp
  · intro lam _ hlam; rw [rhoVLin_bH]; simp [rhoVBasis, hlam]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 7: The representation `W = V ⊗ V*`, its summand `W₀`, and complement `U` -/

noncomputable abbrev WRep : S_mo_497679.Rep K H := VRep.tensor VRep.dual

/-- Matrix coordinates `M : (Z3 × Bool) × (Z3 × Bool) → K` for `W = V ⊗ V*`. -/
abbrev WMat : Type := (Z3 × Bool) × (Z3 × Bool) → K

/-- Standard dual basis functional `proj p` on `VSpace`. -/
noncomputable def dualBasis (p : Z3 × Bool) : Module.Dual K VSpace :=
  LinearMap.proj p

private lemma VSpace_eq_sum (v : VSpace) : v = ∑ p : Z3 × Bool, v p • Pi.single p 1 := by
  funext q
  rw [Finset.sum_apply, Finset.sum_eq_single q]
  · simp
  · intro p _ hp; simp [Ne.symm hp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Linear equivalence `(VSpace ⊗ VSpace*) ≃ₗ[K] WMat`. -/
noncomputable def WToMatAux : (VSpace ⊗[K] Module.Dual K VSpace) ≃ₗ[K] WMat :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun (v : VSpace) =>
          { toFun := fun (f : Module.Dual K VSpace) => fun pq => v pq.1 * f (Pi.single pq.2 1)
            map_add' := fun f1 f2 => by ext pq; simp [mul_add]
            map_smul' := fun c f => by ext pq; simp [mul_left_comm] }
        map_add' := fun v1 v2 => by ext f pq; simp [add_mul]
        map_smul' := fun c v => by ext f pq; simp [mul_assoc] })
    { toFun := fun (M : WMat) =>
        ∑ p : Z3 × Bool, ∑ q : Z3 × Bool, M (p, q) • ((Pi.single p 1 : VSpace) ⊗ₜ[K] dualBasis q)
      map_add' := fun M1 M2 => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    (by
      apply LinearMap.ext; intro M; funext ⟨p0, q0⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_sum, map_smul,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, dualBasis, LinearMap.proj_apply]
      rw [Finset.sum_eq_single p0]
      · rw [Finset.sum_eq_single q0]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [Ne.symm hp]
      · intro h; exact absurd (Finset.mem_univ _) h)
    (by
      apply TensorProduct.ext'
      intro v f
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hf : f = ∑ q : Z3 × Bool, f (Pi.single q 1) • dualBasis q := by
        apply LinearMap.ext; intro x
        conv_lhs => rw [VSpace_eq_sum x]
        simp [map_sum, map_smul, dualBasis, mul_comm]
      conv_rhs => rw [VSpace_eq_sum v, hf]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm])

/-- Linear equivalence `WRep.V ≃ₗ[K] WMat`. -/
noncomputable abbrev WToMat : WRep.V ≃ₗ[K] WMat := WToMatAux

lemma WToMatAux_tmul (v : VSpace) (f : Module.Dual K VSpace) (p q : Z3 × Bool) :
    WToMatAux (v ⊗ₜ[K] f) (p, q) = v p * f (Pi.single q 1) := rfl

/-- Evaluation map `φ : V ⊗ V* → 𝟏`, `v ⊗ f ↦ f v`. -/
noncomputable def evalPhiAux : (VSpace ⊗[K] Module.Dual K VSpace) →ₗ[K] K :=
  TensorProduct.lift
    { toFun := fun (v : VSpace) =>
        { toFun := fun (f : Module.Dual K VSpace) => f v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun v1 v2 => by ext f; simp
      map_smul' := fun c v => by ext f; simp }

noncomputable abbrev evalPhi : WRep.V →ₗ[K] (S_mo_497679.Rep.unit (k := K) (H := H)).V :=
  evalPhiAux

lemma evalPhi_eq_trace (w : WRep.V) :
    evalPhi w = ∑ p : Z3 × Bool, WToMat w (p, p) := by
  have hmain : ∀ w : VSpace ⊗[K] Module.Dual K VSpace,
      evalPhiAux w = ∑ p : Z3 × Bool, WToMatAux w (p, p) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul v f =>
      simp only [evalPhiAux, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, WToMatAux_tmul]
      conv_lhs => rw [VSpace_eq_sum v]
      simp [map_sum, map_smul]
    | add x y hx hy =>
      simp [map_add, hx, hy, Finset.sum_add_distrib]
  exact hmain w

lemma evalPhi_ne_zero : evalPhi ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h ((Pi.single (Z3.z0, false) 1 : VSpace) ⊗ₜ[K] dualBasis (Z3.z0, false))
  change evalPhiAux ((Pi.single (Z3.z0, false) 1 : VSpace) ⊗ₜ[K] dualBasis (Z3.z0, false)) = 0 at h1
  simp [evalPhiAux, dualBasis] at h1

section AbstractTensor
variable {k' H' : Type} [Field k'] [Ring H'] [Bialgebra k' H']

private lemma rep_tensor_tmul {A B : S_mo_497679.Rep k' H'} (h : H') (a : A.V) (b : B.V) :
    (A.tensor B).ρ h (a ⊗ₜ[k'] b) =
      (Module.endTensorEndAlgHom (R := k') (S := k') (A := k'))
        ((Algebra.TensorProduct.map A.ρ B.ρ) (Coalgebra.comul (R := k') h)) (a ⊗ₜ[k'] b) :=
  rfl

private lemma rep_tensor_prim {A B : S_mo_497679.Rep k' H'} {h : H'}
    (hc : Coalgebra.comul (R := k') h = h ⊗ₜ[k'] 1 + 1 ⊗ₜ[k'] h) (a : A.V) (b : B.V) :
    (A.tensor B).ρ h (a ⊗ₜ[k'] b) = A.ρ h a ⊗ₜ[k'] b + a ⊗ₜ[k'] B.ρ h b := by
  rw [rep_tensor_tmul, hc, map_add, map_add, LinearMap.add_apply]
  simp [Module.endTensorEndAlgHom]; rfl

private lemma rep_tensor_grouplike {A B : S_mo_497679.Rep k' H'} {h : H'}
    (hc : Coalgebra.comul (R := k') h = h ⊗ₜ[k'] h) (a : A.V) (b : B.V) :
    (A.tensor B).ρ h (a ⊗ₜ[k'] b) = A.ρ h a ⊗ₜ[k'] B.ρ h b := by
  rw [rep_tensor_tmul, hc]
  simp [Module.endTensorEndAlgHom]; rfl

private lemma rep_tensor_sum {A B : S_mo_497679.Rep k' H'} {ι' : Type*} [Fintype ι']
    {h : H'} {f g : ι' → H'}
    (hc : Coalgebra.comul (R := k') h = ∑ i : ι', f i ⊗ₜ[k'] g i) (a : A.V) (b : B.V) :
    (A.tensor B).ρ h (a ⊗ₜ[k'] b) = ∑ i : ι', A.ρ (f i) a ⊗ₜ[k'] B.ρ (g i) b := by
  rw [rep_tensor_tmul, hc, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => by simp [Module.endTensorEndAlgHom]; rfl

end AbstractTensor

private def asDual (f : VRep.dual.V) : Module.Dual K VSpace := f

private lemma WToMat_tmul' (v : VRep.V) (f : VRep.dual.V) (p q : Z3 × Bool) :
    WToMat (v ⊗ₜ[K] f) (p, q) = v p * asDual f (Pi.single q 1) := rfl

private lemma WToMat_add (a b : VRep.V ⊗[K] VRep.dual.V) (pq : (Z3 × Bool) × (Z3 × Bool)) :
    WToMat (a + b : VRep.V ⊗[K] VRep.dual.V) pq = WToMat a pq + WToMat b pq :=
  congrFun (WToMatAux.map_add a b) pq

private lemma WToMat_sum {ι' : Type*} (s : Finset ι') (g : ι' → VRep.V ⊗[K] VRep.dual.V)
    (pq : (Z3 × Bool) × (Z3 × Bool)) :
    WToMat (∑ i ∈ s, g i : VRep.V ⊗[K] VRep.dual.V) pq = ∑ i ∈ s, WToMat (g i) pq := by
  have h : WToMat (∑ i ∈ s, g i : VRep.V ⊗[K] VRep.dual.V) = ∑ i ∈ s, WToMat (g i) :=
    map_sum WToMatAux g s
  rw [h, Finset.sum_apply]

private lemma WRep_induction {P : WRep.V → Prop}
    (h0 : P 0)
    (ht : ∀ (v : VRep.V) (f : VRep.dual.V), P (v ⊗ₜ[K] f))
    (ha : ∀ x y : WRep.V, P x → P y → P (x + y)) (w : WRep.V) : P w :=
  TensorProduct.induction_on w h0 ht ha

/-- Formulas for the action of the four generators on `WRep`, in matrix coordinates `WToMat`. -/
lemma WToMat_hx (w : WRep.V) (r1 r2 : Z3) (s1 s2 : Bool) :
    WToMat (WRep.ρ hx w) ((r1, s1), (r2, s2)) =
      (if s1 = false then ι (Z3.wpow r1) * WToMat w ((r1, true), (r2, s2)) else 0) +
      (if s2 = true then ι (Z3.wpow r2) * WToMat w ((r1, s1), (r2, false)) else 0) := by
  refine WRep_induction (P := fun w => WToMat (WRep.ρ hx w) ((r1, s1), (r2, s2)) =
      (if s1 = false then ι (Z3.wpow r1) * WToMat w ((r1, true), (r2, s2)) else 0) +
      (if s2 = true then ι (Z3.wpow r2) * WToMat w ((r1, s1), (r2, false)) else 0)) ?_ ?_ ?_ w
  · simp
  · intro v f
    have hact : WRep.ρ hx (v ⊗ₜ[K] f) = VRep.ρ hx v ⊗ₜ[K] f + v ⊗ₜ[K] VRep.dual.ρ hx f :=
      rep_tensor_prim (A := VRep) (B := VRep.dual) comul_hx v f
    rw [hact, WToMat_add, WToMat_tmul', WToMat_tmul', VRep_hx]
    have hdual : asDual (VRep.dual.ρ hx f) (Pi.single (r2, s2) 1) =
        if s2 = true then ι (Z3.wpow r2) * asDual f (Pi.single (r2, false) 1) else 0 := by
      change asDual f (VRep.ρ (HopfAlgebra.antipode K hx) (Pi.single (r2, s2) 1)) = _
      rw [antipode_hx]
      have hv : VRep.ρ hx (Pi.single (r2, s2) 1) =
          if s2 = true then ι (Z3.wpow r2) • Pi.single (r2, false) 1 else 0 := by
        funext ⟨r, s⟩
        rw [VRep_hx]
        cases s2 <;> cases s <;> by_cases hr : r = r2 <;> simp [hr]
      rw [hv]
      split_ifs <;> simp
    rw [hdual, WToMat_tmul', WToMat_tmul']
    split_ifs <;> ring
  · intro x y hx' hy'
    simp only [map_add, Pi.add_apply, hx', hy']
    split_ifs <;> ring

lemma WToMat_hy (w : WRep.V) (r1 r2 : Z3) (s1 s2 : Bool) :
    WToMat (WRep.ρ hy w) ((r1, s1), (r2, s2)) =
      (if s1 = true then WToMat w ((r1, false), (r2, s2)) else 0) +
      (if s2 = false then WToMat w ((r1, s1), (r2, true)) else 0) := by
  refine WRep_induction (P := fun w => WToMat (WRep.ρ hy w) ((r1, s1), (r2, s2)) =
      (if s1 = true then WToMat w ((r1, false), (r2, s2)) else 0) +
      (if s2 = false then WToMat w ((r1, s1), (r2, true)) else 0)) ?_ ?_ ?_ w
  · simp
  · intro v f
    have hact : WRep.ρ hy (v ⊗ₜ[K] f) = VRep.ρ hy v ⊗ₜ[K] f + v ⊗ₜ[K] VRep.dual.ρ hy f :=
      rep_tensor_prim (A := VRep) (B := VRep.dual) comul_hy v f
    rw [hact, WToMat_add, WToMat_tmul', WToMat_tmul', VRep_hy]
    have hdual : asDual (VRep.dual.ρ hy f) (Pi.single (r2, s2) 1) =
        if s2 = false then asDual f (Pi.single (r2, true) 1) else 0 := by
      change asDual f (VRep.ρ (HopfAlgebra.antipode K hy) (Pi.single (r2, s2) 1)) = _
      rw [antipode_hy]
      have hv : VRep.ρ hy (Pi.single (r2, s2) 1) =
          if s2 = false then Pi.single (r2, true) 1 else 0 := by
        funext ⟨r, s⟩
        rw [VRep_hy]
        cases s2 <;> cases s <;> by_cases hr : r = r2 <;> simp [hr]
      rw [hv]
      split_ifs <;> simp
    rw [hdual, WToMat_tmul', WToMat_tmul']
    split_ifs <;> ring
  · intro x y hx' hy'
    simp only [map_add, Pi.add_apply, hx', hy']
    split_ifs <;> ring

lemma WToMat_he (lam : F4) (w : WRep.V) (r1 r2 : Z3) (s1 s2 : Bool) :
    WToMat (WRep.ρ (he lam) w) ((r1, s1), (r2, s2)) =
      if lam = Z3.wpow r1 + Z3.wpow r2 then WToMat w ((r1, s1), (r2, s2)) else 0 := by
  refine WRep_induction (P := fun w => WToMat (WRep.ρ (he lam) w) ((r1, s1), (r2, s2)) =
      if lam = Z3.wpow r1 + Z3.wpow r2 then WToMat w ((r1, s1), (r2, s2)) else 0) ?_ ?_ ?_ w
  · simp
  · intro v f
    have hact : WRep.ρ (he lam) (v ⊗ₜ[K] f) =
        ∑ mu : F4, VRep.ρ (he mu) v ⊗ₜ[K] VRep.dual.ρ (he (lam + mu)) f :=
      rep_tensor_sum (A := VRep) (B := VRep.dual) (comul_he lam) v f
    rw [hact, WToMat_sum]
    have hterm : ∀ mu : F4,
        WToMat (VRep.ρ (he mu) v ⊗ₜ[K] VRep.dual.ρ (he (lam + mu)) f) ((r1, s1), (r2, s2)) =
        if mu = Z3.wpow r1 ∧ lam + mu = Z3.wpow r2 then
          WToMat (v ⊗ₜ[K] f) ((r1, s1), (r2, s2))
        else 0 := by
      intro mu
      rw [WToMat_tmul', WToMat_tmul', VRep_he]
      have hdual : asDual (VRep.dual.ρ (he (lam + mu)) f) (Pi.single (r2, s2) 1) =
          if lam + mu = Z3.wpow r2 then asDual f (Pi.single (r2, s2) 1) else 0 := by
        change asDual f (VRep.ρ (HopfAlgebra.antipode K (he (lam + mu))) (Pi.single (r2, s2) 1)) = _
        rw [antipode_he]
        have hv : VRep.ρ (he (lam + mu)) (Pi.single (r2, s2) 1) =
            if lam + mu = Z3.wpow r2 then Pi.single (r2, s2) 1 else 0 := by
          funext ⟨r, s⟩
          rw [VRep_he]
          by_cases h1 : lam + mu = Z3.wpow r2
          · rw [if_pos h1]
            by_cases h2 : (r, s) = (r2, s2)
            · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp [h1]
            · simp [h2]
          · rw [if_neg h1]
            by_cases h2 : (r, s) = (r2, s2)
            · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp [h1]
            · simp [h2]
        rw [hv]
        split_ifs <;> simp
      rw [hdual]
      by_cases h1 : mu = Z3.wpow r1
      · simp [h1]
      · simp [h1]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (Z3.wpow r1)]
    · have hiff : lam + Z3.wpow r1 = Z3.wpow r2 ↔ lam = Z3.wpow r1 + Z3.wpow r2 := by
        constructor
        · intro h
          calc
            lam = (lam + Z3.wpow r1) + Z3.wpow r1 := by rw [add_assoc, F4.add_self, add_zero]
            _ = Z3.wpow r2 + Z3.wpow r1 := by rw [h]
            _ = Z3.wpow r1 + Z3.wpow r2 := add_comm _ _
        · intro h
          rw [h, add_comm (Z3.wpow r1), add_assoc, F4.add_self, add_zero]
      simp [hiff]
    · intro mu _ hmu; simp [hmu]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x y hx' hy'
    simp only [map_add, Pi.add_apply, hx', hy']
    split_ifs <;> simp

lemma WToMat_hg (w : WRep.V) (r1 r2 : Z3) (s1 s2 : Bool) :
    WToMat (WRep.ρ hg w) ((r1, s1), (r2, s2)) =
      WToMat w ((r1 + Z3.z1, s1), (r2 + Z3.z1, s2)) := by
  refine WRep_induction (P := fun w => WToMat (WRep.ρ hg w) ((r1, s1), (r2, s2)) =
      WToMat w ((r1 + Z3.z1, s1), (r2 + Z3.z1, s2))) ?_ ?_ ?_ w
  · simp
  · intro v f
    have hact : WRep.ρ hg (v ⊗ₜ[K] f) = VRep.ρ hg v ⊗ₜ[K] VRep.dual.ρ hg f :=
      rep_tensor_grouplike (A := VRep) (B := VRep.dual) comul_hg v f
    rw [hact, WToMat_tmul', WToMat_tmul', VRep_hg]
    have hdual : asDual (VRep.dual.ρ hg f) (Pi.single (r2, s2) 1) =
        asDual f (Pi.single (r2 + Z3.z1, s2) 1) := by
      change asDual f (VRep.ρ (HopfAlgebra.antipode K hg) (Pi.single (r2, s2) 1)) = _
      have hv : VRep.ρ (HopfAlgebra.antipode K hg) (Pi.single (r2, s2) 1) =
          Pi.single (r2 + Z3.z1, s2) 1 := by
        funext ⟨r, s⟩
        rw [VRep_antipode_hg]
        have hiff : (r + Z3.z2, s) = (r2, s2) ↔ (r, s) = (r2 + Z3.z1, s2) := by
          simp only [Prod.mk.injEq, and_congr_left_iff]
          intro _
          cases r <;> cases r2 <;> decide
        simp [Pi.single_apply, hiff]
      rw [hv]
    rw [hdual]
  · intro x y hx' hy'
    simp [map_add, hx', hy']

lemma evalPhi_isHom : S_mo_497679.Rep.IsHom evalPhi := by
  apply isHom_of_gens
  · intro w
    rw [evalPhi_eq_trace, evalPhi_eq_trace]
    change (∑ p : Z3 × Bool, WToMat (WRep.ρ hx w) (p, p)) = counitH hx * _
    have hcx : counitH hx = 0 := by
      unfold hx; rw [map_sum]; refine Finset.sum_eq_zero fun lam _ => by simp [counitH_bH]
    rw [hcx, zero_mul, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [WToMat_hx, K_add_self]
  · intro w
    rw [evalPhi_eq_trace, evalPhi_eq_trace]
    change (∑ p : Z3 × Bool, WToMat (WRep.ρ hy w) (p, p)) = counitH hy * _
    have hcy : counitH hy = 0 := by
      unfold hy; rw [map_sum]; refine Finset.sum_eq_zero fun lam _ => by simp [counitH_bH]
    rw [hcy, zero_mul, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [WToMat_hy, K_add_self]
  · intro lam w
    rw [evalPhi_eq_trace, evalPhi_eq_trace]
    change (∑ p : Z3 × Bool, WToMat (WRep.ρ (he lam) w) (p, p)) =
      counitH (he lam) * ∑ p : Z3 × Bool, WToMat w (p, p)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Fintype.sum_bool, WToMat_he, F4.add_self]
    simp only [he, counitH_bH, true_and]
    split_ifs <;> simp
  · intro w
    rw [evalPhi_eq_trace, evalPhi_eq_trace]
    change (∑ p : Z3 × Bool, WToMat (WRep.ρ hg w) (p, p)) = counitH hg * _
    have hcg : counitH hg = 1 := by
      unfold hg; rw [map_sum, Finset.sum_eq_single (0 : F4)]
      · simp [counitH_bH]
      · intro l _ hl; simp [counitH_bH, hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcg, one_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [WToMat_hg]
    exact Fintype.sum_equiv (Equiv.addRight Z3.z1) _ _ (fun _ => rfl)

/-! ### Section 8: Explicit 4-dimensional projection `πW : W → K⁴`, `W₀`, and `U` -/

abbrev W0Space : Type := Fin 4 → K

/-- The 4-coordinate `H`-equivariant projection `WRep.V →ₗ[K] W0Space`. -/
noncomputable def projW0 : WRep.V →ₗ[K] W0Space where
  toFun w i :=
    match i with
    | ⟨0, _⟩ => ∑ r : Z3, (WToMat w ((r, false), (r, false)) + WToMat w ((r, true), (r, true)))
    | ⟨1, _⟩ => ∑ r : Z3, ι (Z3.wpow (-r)) * WToMat w ((r, false), (r, true))
    | ⟨2, _⟩ => ∑ r : Z3, WToMat w ((r, true), (r, false))
    | ⟨3, _⟩ => ∑ r : Z3, ι (Z3.wpow (-r)) * WToMat w ((r, true), (r, true))
  map_add' x y := by
    ext i; fin_cases i
    · simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    · simp [map_add, mul_add, Finset.sum_add_distrib]
    · simp [map_add, Finset.sum_add_distrib]
    · simp [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i; fin_cases i <;> simp [map_smul, Finset.mul_sum, mul_add, mul_left_comm]

/-- The 4-dimensional embedding `W0Space →ₗ[K] WRep.V`. -/
noncomputable def embedW0Mat : W0Space →ₗ[K] WMat where
  toFun v pq :=
    if pq.1.1 = pq.2.1 then
      match pq.1.2, pq.2.2 with
      | false, false => v 0 + v 3 * ι (Z3.wpow pq.1.1)
      | false, true => v 1 * ι (Z3.wpow pq.1.1)
      | true, false => v 2
      | true, true => v 3 * ι (Z3.wpow pq.1.1)
    else 0
  map_add' x y := by
    ext ⟨⟨r1, s1⟩, ⟨r2, s2⟩⟩
    by_cases hr : r1 = r2
    · cases s1 <;> cases s2 <;> simp [hr] <;> ring
    · simp [hr]
  map_smul' c x := by
    ext ⟨⟨r1, s1⟩, ⟨r2, s2⟩⟩
    by_cases hr : r1 = r2
    · cases s1 <;> cases s2 <;> simp [hr] <;> ring
    · simp [hr]

noncomputable def embedW0 : W0Space →ₗ[K] WRep.V :=
  WToMat.symm.toLinearMap.comp embedW0Mat

lemma Z3_sum_one_K : (∑ _r : Z3, (1 : K)) = 1 := by
  rw [Z3.sum_univ_eq]
  calc
    (1 : K) + 1 + 1 = (1 + 1) + 1 := rfl
    _ = 0 + 1 := by rw [K_add_self]
    _ = 1 := zero_add 1

lemma Z3_sum_wpow_K : (∑ r : Z3, ι (Z3.wpow r)) = 0 := by
  rw [Z3.sum_univ_eq]
  change (1 : K) + omega + (omega + 1) = 0
  calc
    (1 : K) + omega + (omega + 1) = (1 + 1) + (omega + omega) := by ring
    _ = 0 + 0 := by rw [K_add_self, K_add_self]
    _ = 0 := add_zero 0

lemma projW0_embedW0 (v : W0Space) : projW0 (embedW0 v) = v := by
  have hmat : WToMat (embedW0 v) = embedW0Mat v := WToMat.apply_symm_apply _
  ext i
  fin_cases i
  · change (∑ r : Z3, (WToMat (embedW0 v) ((r, false), (r, false)) +
      WToMat (embedW0 v) ((r, true), (r, true)))) = v 0
    rw [hmat]
    simp only [embedW0Mat, LinearMap.coe_mk, AddHom.coe_mk, ite_true]
    have hsimp : ∀ r : Z3, (v 0 + v 3 * ι (Z3.wpow r)) + v 3 * ι (Z3.wpow r) = v 0 := by
      intro r; rw [add_assoc, K_add_self, add_zero]
    simp_rw [hsimp, Finset.sum_const, Finset.card_univ]
    have : (∑ _r : Z3, v 0) = v 0 * ∑ _r : Z3, (1 : K) := by
      rw [Finset.mul_sum]; simp
    simpa [Finset.sum_const] using this.trans (by rw [Z3_sum_one_K, mul_one])
  · change (∑ r : Z3, ι (Z3.wpow (-r)) * WToMat (embedW0 v) ((r, false), (r, true))) = v 1
    rw [hmat]
    simp only [embedW0Mat, LinearMap.coe_mk, AddHom.coe_mk, ite_true]
    have hsimp : ∀ r : Z3, ι (Z3.wpow (-r)) * (v 1 * ι (Z3.wpow r)) = v 1 := by
      intro r
      calc
        ι (Z3.wpow (-r)) * (v 1 * ι (Z3.wpow r)) = v 1 * (ι (Z3.wpow (-r)) * ι (Z3.wpow r)) := by ring
        _ = v 1 * ι (Z3.wpow (-r) * Z3.wpow r) := by rw [map_mul]
        _ = v 1 * 1 := by rw [Z3.wpow_neg_mul, map_one]
        _ = v 1 := mul_one _
    simp_rw [hsimp]
    have : (∑ _r : Z3, v 1) = v 1 * ∑ _r : Z3, (1 : K) := by rw [Finset.mul_sum]; simp
    exact this.trans (by rw [Z3_sum_one_K, mul_one])
  · change (∑ r : Z3, WToMat (embedW0 v) ((r, true), (r, false))) = v 2
    rw [hmat]
    simp only [embedW0Mat, LinearMap.coe_mk, AddHom.coe_mk, ite_true]
    have : (∑ _r : Z3, v 2) = v 2 * ∑ _r : Z3, (1 : K) := by rw [Finset.mul_sum]; simp
    exact this.trans (by rw [Z3_sum_one_K, mul_one])
  · change (∑ r : Z3, ι (Z3.wpow (-r)) * WToMat (embedW0 v) ((r, true), (r, true))) = v 3
    rw [hmat]
    simp only [embedW0Mat, LinearMap.coe_mk, AddHom.coe_mk, ite_true]
    have hsimp : ∀ r : Z3, ι (Z3.wpow (-r)) * (v 3 * ι (Z3.wpow r)) = v 3 := by
      intro r
      calc
        ι (Z3.wpow (-r)) * (v 3 * ι (Z3.wpow r)) = v 3 * (ι (Z3.wpow (-r)) * ι (Z3.wpow r)) := by ring
        _ = v 3 * ι (Z3.wpow (-r) * Z3.wpow r) := by rw [map_mul]
        _ = v 3 * 1 := by rw [Z3.wpow_neg_mul, map_one]
        _ = v 3 := mul_one _
    simp_rw [hsimp]
    have : (∑ _r : Z3, v 3) = v 3 * ∑ _r : Z3, (1 : K) := by rw [Finset.mul_sum]; simp
    exact this.trans (by rw [Z3_sum_one_K, mul_one])

/-- Explicit `H`-action on `W0Space` via the generators, lifted from `WRep` via `projW0 ∘ ρ ∘ embedW0`
once we verify that `embedW0 ∘ projW0` commutes with all four generators! -/
lemma projW0_hx (w : WRep.V) :
    projW0 (WRep.ρ hx w) = ![0, projW0 w 0, 0, projW0 w 2] := by
  ext i
  fin_cases i
  · change (∑ r : Z3, (WToMat (WRep.ρ hx w) ((r, false), (r, false)) +
      WToMat (WRep.ρ hx w) ((r, true), (r, true)))) = 0
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [WToMat_hx, K_add_self]
  · change (∑ r : Z3, ι (Z3.wpow (-r)) * WToMat (WRep.ρ hx w) ((r, false), (r, true))) =
      ∑ r : Z3, (WToMat w ((r, false), (r, false)) + WToMat w ((r, true), (r, true)))
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [WToMat_hx]
    simp only [ite_true]
    calc
      ι (Z3.wpow (-r)) * (ι (Z3.wpow r) * WToMat w ((r, true), (r, true)) +
          ι (Z3.wpow r) * WToMat w ((r, false), (r, false)))
        = (ι (Z3.wpow (-r)) * ι (Z3.wpow r)) *
            (WToMat w ((r, false), (r, false)) + WToMat w ((r, true), (r, true))) := by ring
      _ = ι (Z3.wpow (-r) * Z3.wpow r) *
            (WToMat w ((r, false), (r, false)) + WToMat w ((r, true), (r, true))) := by rw [map_mul]
      _ = WToMat w ((r, false), (r, false)) + WToMat w ((r, true), (r, true)) := by
            rw [Z3.wpow_neg_mul, map_one, one_mul]
  · change (∑ r : Z3, WToMat (WRep.ρ hx w) ((r, true), (r, false))) = 0
    refine Finset.sum_eq_zero fun r _ => by simp [WToMat_hx]
  · change (∑ r : Z3, ι (Z3.wpow (-r)) * WToMat (WRep.ρ hx w) ((r, true), (r, true))) =
      ∑ r : Z3, WToMat w ((r, true), (r, false))
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [WToMat_hx]
    simp only [Bool.true_eq_false, ite_false, zero_add, ite_true]
    calc
      ι (Z3.wpow (-r)) * (ι (Z3.wpow r) * WToMat w ((r, true), (r, false)))
        = ι (Z3.wpow (-r) * Z3.wpow r) * WToMat w ((r, true), (r, false)) := by
            rw [map_mul, mul_assoc]
      _ = WToMat w ((r, true), (r, false)) := by rw [Z3.wpow_neg_mul, map_one, one_mul]

lemma projW0_hy (w : WRep.V) :
    projW0 (WRep.ρ hy w) = ![0, 0, projW0 w 0, projW0 w 1] := by
  ext i
  fin_cases i
  · change (∑ r : Z3, (WToMat (WRep.ρ hy w) ((r, false), (r, false)) +
      WToMat (WRep.ρ hy w) ((r, true), (r, true)))) = 0
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [WToMat_hy, K_add_self]
  · change (∑ r : Z3, ι (Z3.wpow (-r)) * WToMat (WRep.ρ hy w) ((r, false), (r, true))) = 0
    refine Finset.sum_eq_zero fun r _ => by simp [WToMat_hy]
  · change (∑ r : Z3, WToMat (WRep.ρ hy w) ((r, true), (r, false))) =
      ∑ r : Z3, (WToMat w ((r, false), (r, false)) + WToMat w ((r, true), (r, true)))
    refine Finset.sum_congr rfl fun r _ => by simp [WToMat_hy]
  · change (∑ r : Z3, ι (Z3.wpow (-r)) * WToMat (WRep.ρ hy w) ((r, true), (r, true))) =
      ∑ r : Z3, ι (Z3.wpow (-r)) * WToMat w ((r, false), (r, true))
    refine Finset.sum_congr rfl fun r _ => by simp [WToMat_hy]

lemma projW0_he (lam : F4) (w : WRep.V) :
    projW0 (WRep.ρ (he lam) w) = if lam = 0 then projW0 w else 0 := by
  funext i
  fin_cases i
  · change (∑ r : Z3, (WToMat (WRep.ρ (he lam) w) ((r, false), (r, false)) +
      WToMat (WRep.ρ (he lam) w) ((r, true), (r, true)))) =
      (if lam = 0 then projW0 w else 0) 0
    simp only [WToMat_he, F4.add_self]
    split_ifs <;> simp [projW0]
  · change (∑ r : Z3, ι (Z3.wpow (-r)) * WToMat (WRep.ρ (he lam) w) ((r, false), (r, true))) =
      (if lam = 0 then projW0 w else 0) 1
    simp only [WToMat_he, F4.add_self]
    split_ifs <;> simp [projW0]
  · change (∑ r : Z3, WToMat (WRep.ρ (he lam) w) ((r, true), (r, false))) =
      (if lam = 0 then projW0 w else 0) 2
    simp only [WToMat_he, F4.add_self]
    split_ifs <;> simp [projW0]
  · change (∑ r : Z3, ι (Z3.wpow (-r)) * WToMat (WRep.ρ (he lam) w) ((r, true), (r, true))) =
      (if lam = 0 then projW0 w else 0) 3
    simp only [WToMat_he, F4.add_self]
    split_ifs <;> simp [projW0]

lemma projW0_hg (w : WRep.V) :
    projW0 (WRep.ρ hg w) = ![projW0 w 0, omega * projW0 w 1, projW0 w 2, omega * projW0 w 3] := by
  have hshift : ∀ f : Z3 → K,
      (∑ r : Z3, ι (Z3.wpow (-r)) * f (r + Z3.z1)) =
      omega * ∑ r : Z3, ι (Z3.wpow (-r)) * f r := by
    intro f
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight Z3.z1) _ _ fun r => ?_
    change ι (Z3.wpow (-r)) * f (r + Z3.z1) = omega * (ι (Z3.wpow (-(r + Z3.z1))) * f (r + Z3.z1))
    have hw : ι (Z3.wpow (-r)) = omega * ι (Z3.wpow (-(r + Z3.z1))) := by
      have : Z3.wpow (-r) = F4.w * Z3.wpow (-(r + Z3.z1)) := by cases r <;> rfl
      rw [this, map_mul]; rfl
    rw [hw, mul_assoc]
  ext i
  fin_cases i
  · change (∑ r : Z3, (WToMat (WRep.ρ hg w) ((r, false), (r, false)) +
      WToMat (WRep.ρ hg w) ((r, true), (r, true)))) =
      ∑ r : Z3, (WToMat w ((r, false), (r, false)) + WToMat w ((r, true), (r, true)))
    simp_rw [WToMat_hg]
    exact Fintype.sum_equiv (Equiv.addRight Z3.z1) _ _ (fun _ => rfl)
  · change (∑ r : Z3, ι (Z3.wpow (-r)) * WToMat (WRep.ρ hg w) ((r, false), (r, true))) =
      omega * ∑ r : Z3, ι (Z3.wpow (-r)) * WToMat w ((r, false), (r, true))
    simp_rw [WToMat_hg]
    exact hshift (fun r => WToMat w ((r, false), (r, true)))
  · change (∑ r : Z3, WToMat (WRep.ρ hg w) ((r, true), (r, false))) =
      ∑ r : Z3, WToMat w ((r, true), (r, false))
    simp_rw [WToMat_hg]
    exact Fintype.sum_equiv (Equiv.addRight Z3.z1) _ _ (fun _ => rfl)
  · change (∑ r : Z3, ι (Z3.wpow (-r)) * WToMat (WRep.ρ hg w) ((r, true), (r, true))) =
      omega * ∑ r : Z3, ι (Z3.wpow (-r)) * WToMat w ((r, true), (r, true))
    simp_rw [WToMat_hg]
    exact hshift (fun r => WToMat w ((r, true), (r, true)))

lemma embedW0_hx (v : W0Space) :
    WRep.ρ hx (embedW0 v) = embedW0 ![0, v 0, 0, v 2] := by
  apply WToMat.injective
  funext ⟨⟨r1, s1⟩, ⟨r2, s2⟩⟩
  rw [WToMat_hx]
  have hm : WToMat (embedW0 v) = embedW0Mat v := WToMat.apply_symm_apply _
  have hm' : WToMat (embedW0 ![0, v 0, 0, v 2]) = embedW0Mat ![0, v 0, 0, v 2] :=
    WToMat.apply_symm_apply _
  rw [hm, hm']
  unfold embedW0Mat
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hr : r1 = r2
  · subst hr
    cases s1 <;> cases s2 <;> simp
    · ring
    · calc
        ι (Z3.wpow r1) * (v 3 * ι (Z3.wpow r1)) +
            ι (Z3.wpow r1) * (v 0 + v 3 * ι (Z3.wpow r1))
          = v 0 * ι (Z3.wpow r1) +
            (ι (Z3.wpow r1) * (v 3 * ι (Z3.wpow r1)) +
              ι (Z3.wpow r1) * (v 3 * ι (Z3.wpow r1))) := by ring
        _ = v 0 * ι (Z3.wpow r1) + 0 := by rw [K_add_self]
        _ = v 0 * ι (Z3.wpow r1) := add_zero _
    · ring
  · simp [hr]

lemma embedW0_hy (v : W0Space) :
    WRep.ρ hy (embedW0 v) = embedW0 ![0, 0, v 0, v 1] := by
  apply WToMat.injective
  funext ⟨⟨r1, s1⟩, ⟨r2, s2⟩⟩
  rw [WToMat_hy]
  have hm : WToMat (embedW0 v) = embedW0Mat v := WToMat.apply_symm_apply _
  have hm' : WToMat (embedW0 ![0, 0, v 0, v 1]) = embedW0Mat ![0, 0, v 0, v 1] :=
    WToMat.apply_symm_apply _
  rw [hm, hm']
  unfold embedW0Mat
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hr : r1 = r2
  · subst hr
    cases s1 <;> cases s2 <;> simp [K_add_self, add_assoc]
  · simp [hr]

lemma embedW0_he (lam : F4) (v : W0Space) :
    WRep.ρ (he lam) (embedW0 v) = if lam = 0 then embedW0 v else 0 := by
  apply WToMat.injective
  funext ⟨⟨r1, s1⟩, ⟨r2, s2⟩⟩
  rw [WToMat_he]
  have hm : WToMat (embedW0 v) = embedW0Mat v := WToMat.apply_symm_apply _
  by_cases hr : r1 = r2
  · subst hr
    simp only [F4.add_self]
    split_ifs <;> simp [hm]
  · have h0 : WToMat (embedW0 v) ((r1, s1), (r2, s2)) = 0 := by
      rw [hm]; simp [embedW0Mat, hr]
    split_ifs <;> simp [h0]

lemma embedW0_hg (v : W0Space) :
    WRep.ρ hg (embedW0 v) = embedW0 ![v 0, omega * v 1, v 2, omega * v 3] := by
  apply WToMat.injective
  funext ⟨⟨r1, s1⟩, ⟨r2, s2⟩⟩
  rw [WToMat_hg]
  have hm : WToMat (embedW0 v) = embedW0Mat v := WToMat.apply_symm_apply _
  have hm' : WToMat (embedW0 ![v 0, omega * v 1, v 2, omega * v 3]) =
      embedW0Mat ![v 0, omega * v 1, v 2, omega * v 3] := WToMat.apply_symm_apply _
  rw [hm, hm']
  unfold embedW0Mat
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hr_iff : r1 + Z3.z1 = r2 + Z3.z1 ↔ r1 = r2 := add_left_inj Z3.z1
  by_cases hr : r1 = r2
  · subst hr
    have hw : ι (Z3.wpow (r1 + Z3.z1)) = omega * ι (Z3.wpow r1) := by
      have : Z3.wpow (r1 + Z3.z1) = F4.w * Z3.wpow r1 := by cases r1 <;> rfl
      rw [this, map_mul]; rfl
    cases s1 <;> cases s2 <;> simp [hw] <;> ring
  · have hr' : ¬ (r1 + Z3.z1 = r2 + Z3.z1) := fun h => hr (hr_iff.mp h)
    simp [hr, hr']

/-- The idempotent projection `P = embedW0 ∘ projW0 : WRep.V →ₗ[K] WRep.V` is `H`-equivariant! -/
noncomputable def projEnd : WRep.V →ₗ[K] WRep.V :=
  embedW0.comp projW0

lemma projEnd_isHom : S_mo_497679.Rep.IsHom projEnd := by
  apply isHom_of_gens
  · intro w; simp only [projEnd, LinearMap.comp_apply, embedW0_hx, projW0_hx]
  · intro w; simp only [projEnd, LinearMap.comp_apply, embedW0_hy, projW0_hy]
  · intro lam w
    simp only [projEnd, LinearMap.comp_apply, embedW0_he, projW0_he]
    split_ifs <;> simp
  · intro w; simp only [projEnd, LinearMap.comp_apply, embedW0_hg, projW0_hg]

lemma projEnd_idem (w : WRep.V) : projEnd (projEnd w) = projEnd w := by
  simp [projEnd, projW0_embedW0]

/-- Define `W₀` as a representation on `W0Space`, with action `h ↦ projW0 ∘ WRep.ρ h ∘ embedW0`. -/
noncomputable def rhoW0 : H →ₐ[K] Module.End K W0Space where
  toFun h := projW0.comp ((WRep.ρ h).comp embedW0)
  map_one' := by
    apply LinearMap.ext; intro v; simp [projW0_embedW0]
  map_mul' h1 h2 := by
    apply LinearMap.ext; intro v
    have hcom := projEnd_isHom h2 (embedW0 v)
    simp only [projEnd, LinearMap.comp_apply] at hcom
    have h1' : embedW0 (projW0 (WRep.ρ h2 (embedW0 v))) = WRep.ρ h2 (embedW0 v) := by
      rw [hcom, projW0_embedW0]
    simp [LinearMap.comp_apply, map_mul, h1']
  map_zero' := by apply LinearMap.ext; intro v; simp
  map_add' h1 h2 := by apply LinearMap.ext; intro v; simp [map_add]
  commutes' c := by
    apply LinearMap.ext; intro v
    simp [Algebra.algebraMap_eq_smul_one, projW0_embedW0]

noncomputable abbrev W0Rep : S_mo_497679.Rep K H where
  V := W0Space
  ρ := rhoW0

/-- The complementary submodule `U_sub = ker(projW0)` of `WRep.V`. -/
noncomputable def Usub : Submodule K WRep.V := LinearMap.ker projW0

lemma Usub_inv (h : H) (u : WRep.V) (hu : u ∈ Usub) : WRep.ρ h u ∈ Usub := by
  rw [Usub, LinearMap.mem_ker] at hu ⊢
  have hcom := projEnd_isHom h u
  simp only [projEnd, LinearMap.comp_apply, hu, map_zero] at hcom
  have h1 := congrArg projW0 hcom
  rw [projW0_embedW0, map_zero] at h1
  exact h1

noncomputable def URep : S_mo_497679.Rep K H where
  V := Usub
  ρ :=
    { toFun := fun h => LinearMap.restrict (WRep.ρ h) (fun u hu => Usub_inv h u hu)
      map_one' := by ext ⟨u, hu⟩; simp
      map_mul' := fun h1 h2 => by ext ⟨u, hu⟩; simp [map_mul]
      map_zero' := by ext ⟨u, hu⟩; simp
      map_add' := fun h1 h2 => by ext ⟨u, hu⟩; simp [map_add]
      commutes' := fun c => by ext ⟨u, hu⟩; simp [Algebra.algebraMap_eq_smul_one] }

/-- Explicit `H`-equivariant isomorphism `W ≃ W₀ ⊕ U`. -/
noncomputable def equivW : WRep.V ≃ₗ[K] (W0Rep.sum URep).V :=
  LinearEquiv.ofLinearMap
    { toFun := fun w => (projW0 w, ⟨w - projEnd w, by
        rw [Usub, LinearMap.mem_ker, map_sub]
        simp [projEnd, projW0_embedW0]⟩)
      map_add' := fun x y => by
        apply Prod.ext
        · exact map_add projW0 x y
        · apply Subtype.ext; change (x + y) - projEnd (x + y) = (x - projEnd x) + (y - projEnd y)
          rw [map_add]; abel
      map_smul' := fun c x => by
        apply Prod.ext
        · exact map_smul projW0 c x
        · apply Subtype.ext; change (c • x) - projEnd (c • x) = c • (x - projEnd x)
          rw [map_smul, smul_sub] }
    { toFun := fun p => embedW0 p.1 + p.2.1
      map_add' := fun p q => by
        rcases p with ⟨v1, u1⟩; rcases q with ⟨v2, u2⟩
        change embedW0 (v1 + v2) + (u1.1 + u2.1) = (embedW0 v1 + u1.1) + (embedW0 v2 + u2.1)
        rw [map_add]; abel
      map_smul' := fun c p => by
        rcases p with ⟨v, u⟩
        change embedW0 (c • v) + c • u.1 = c • (embedW0 v + u.1)
        rw [map_smul, smul_add] }
    (by
      apply LinearMap.ext; rintro ⟨v, ⟨u, hu⟩⟩
      apply Prod.ext
      · change projW0 (embedW0 v + u) = v
        rw [map_add, projW0_embedW0]
        rw [Usub, LinearMap.mem_ker] at hu
        rw [hu, add_zero]
      · apply Subtype.ext
        change (embedW0 v + u) - embedW0 (projW0 (embedW0 v + u)) = u
        rw [map_add, projW0_embedW0]
        rw [Usub, LinearMap.mem_ker] at hu
        rw [hu, add_zero, add_sub_cancel_left])
    (by
      apply LinearMap.ext; intro w
      change embedW0 (projW0 w) + (w - embedW0 (projW0 w)) = w
      exact add_sub_cancel _ _)

lemma equivW_isHom (h : H) (w : WRep.V) :
    equivW (WRep.ρ h w) = (W0Rep.sum URep).ρ h (equivW w) := by
  have hcom := projEnd_isHom h w
  simp only [projEnd, LinearMap.comp_apply] at hcom
  apply Prod.ext
  · change projW0 (WRep.ρ h w) = projW0 (WRep.ρ h (embedW0 (projW0 w)))
    have := congrArg projW0 hcom
    simpa [projW0_embedW0] using this
  · apply Subtype.ext
    change WRep.ρ h w - projEnd (WRep.ρ h w) = WRep.ρ h (w - projEnd w)
    rw [map_sub, ← projEnd_isHom h w]

/-- The map `ψ : W₀ → 𝟏` given by `v ↦ v 0` satisfies `evalPhi w = ψ (equivW w).1`. -/
noncomputable def psiW0 : W0Rep.V →ₗ[K] (S_mo_497679.Rep.unit (k := K) (H := H)).V where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma evalPhi_factors (w : WRep.V) : evalPhi w = psiW0 (equivW w).1 := by
  rw [evalPhi_eq_trace]
  change (∑ p : Z3 × Bool, WToMat w (p, p)) = projW0 w 0
  rw [Fintype.sum_prod_type]
  change (∑ r : Z3, ∑ s : Bool, WToMat w ((r, s), (r, s))) =
    ∑ r : Z3, (WToMat w ((r, false), (r, false)) + WToMat w ((r, true), (r, true)))
  refine Finset.sum_congr rfl fun r _ => by simp [add_comm]

lemma psiW0_isHom : S_mo_497679.Rep.IsHom psiW0 := by
  intro h v
  have h1 := evalPhi_isHom h (embedW0 v)
  rw [evalPhi_factors, evalPhi_factors] at h1
  have he1 : (equivW (WRep.ρ h (embedW0 v))).1 = W0Rep.ρ h v := rfl
  have he2 : (equivW (embedW0 v)).1 = v := projW0_embedW0 v
  rw [he1, he2] at h1
  exact h1

/-! ### Section 9: `W₀` is indecomposable and NOT self-dual -/

lemma W0Rep_hx (v : W0Space) : W0Rep.ρ hx v = ![0, v 0, 0, v 2] := by
  change projW0 (WRep.ρ hx (embedW0 v)) = _
  rw [projW0_hx, projW0_embedW0]

lemma W0Rep_hy (v : W0Space) : W0Rep.ρ hy v = ![0, 0, v 0, v 1] := by
  change projW0 (WRep.ρ hy (embedW0 v)) = _
  rw [projW0_hy, projW0_embedW0]

lemma W0Rep_hg (v : W0Space) : W0Rep.ρ hg v = ![v 0, omega * v 1, v 2, omega * v 3] := by
  change projW0 (WRep.ρ hg (embedW0 v)) = _
  rw [projW0_hg, projW0_embedW0]

lemma W0Rep_antipode_hg (v : W0Space) :
    W0Rep.ρ (HopfAlgebra.antipode K hg) v =
      ![v 0, (omega + 1) * v 1, v 2, (omega + 1) * v 3] := by
  have hS : HopfAlgebra.antipode K hg = hg * hg := by
    rw [antipode_hg]
    unfold hg
    rw [Finset.sum_mul]
    have hterm : ∀ lam : F4, bH ⟨false, false, lam, Z3.z1⟩ * ∑ l : F4, bH ⟨false, false, l, Z3.z1⟩ =
        bH ⟨false, false, lam, Z3.z2⟩ := by
      intro lam
      rw [Finset.mul_sum, Finset.sum_eq_single (Z3.wpow Z3.z1 * lam)]
      · rw [bH_mul, Finset.sum_eq_single ⟨false, false, lam, Z3.z2⟩]
        · have hz : Z3.z2 = Z3.z1 + Z3.z1 := rfl
          simp [mulCoeff, hz, Z3.wpowBool_false, mulXY]
        · intro w _ hw
          have hmc : mulCoeff ⟨false, false, lam, Z3.z1⟩
              ⟨false, false, Z3.wpow Z3.z1 * lam, Z3.z1⟩ w = 0 := by
            unfold mulCoeff; split_ifs with h1
            · rw [Z3.wpowBool_false, one_mul, mulXY_right_one, if_neg]
              intro h2; apply hw; cases w; simp only at h1 h2
              rcases h1 with ⟨rfl, _, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
            · rfl
          simp [hmc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l _ hl
        rw [bH_mul]; refine Finset.sum_eq_zero fun w _ => by simp [mulCoeff, hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm]
  rw [hS, map_mul, Module.End.mul_apply, W0Rep_hg, W0Rep_hg]
  ext i; fin_cases i <;> simp [← mul_assoc, ← sq, omega_sq]

/-- Every nonzero element of `W₀` can be hit by an element of `H` to produce a nonzero scalar
multiple of the socle basis vector `![0, 0, 0, 1]`. -/
lemma W0Rep_hit_socle (v : W0Space) (hv : v ≠ 0) :
    ∃ (h : H) (c : K), c ≠ 0 ∧ W0Rep.ρ h v = c • ![0, 0, 0, 1] := by
  by_cases h0 : v 0 ≠ 0
  · refine ⟨hx * hy, v 0, h0, ?_⟩
    rw [map_mul, Module.End.mul_apply, W0Rep_hy, W0Rep_hx]
    ext i; fin_cases i <;> simp
  · push Not at h0
    by_cases h1 : v 1 ≠ 0
    · refine ⟨hy, v 1, h1, ?_⟩
      rw [W0Rep_hy, h0]
      ext i; fin_cases i <;> simp
    · push Not at h1
      by_cases h2 : v 2 ≠ 0
      · refine ⟨hx, v 2, h2, ?_⟩
        rw [W0Rep_hx, h0]
        ext i; fin_cases i <;> simp
      · push Not at h2
        have h3 : v 3 ≠ 0 := by
          intro h3
          apply hv
          ext i; fin_cases i <;> assumption
        refine ⟨1, v 3, h3, ?_⟩
        simp only [map_one, Module.End.one_apply]
        ext i; fin_cases i <;> simp [h0, h1, h2]

lemma W0Rep_isIndecomposable : W0Rep.IsIndecomposable := by
  refine ⟨⟨![0, 0, 0, 1], 0, fun h => by
    have h1 := congrFun h 3
    change (1 : K) = 0 at h1
    exact one_ne_zero h1⟩, ?_⟩
  intro B C ⟨e, he⟩
  by_contra h
  rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at h
  rcases h with ⟨hB, hC⟩
  obtain ⟨b0, hb0⟩ := exists_ne (0 : B.V)
  obtain ⟨c0, hc0⟩ := exists_ne (0 : C.V)
  let p1 : (B.sum C).V := (b0, 0)
  let p2 : (B.sum C).V := (0, c0)
  let v1 : W0Space := e.symm p1
  let v2 : W0Space := e.symm p2
  have hv1 : v1 ≠ 0 := fun h0 => hb0 (by
    have h1 := congrArg e h0
    dsimp only [v1] at h1
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    exact congrArg Prod.fst h1)
  have hv2 : v2 ≠ 0 := fun h0 => hc0 (by
    have h1 := congrArg e h0
    dsimp only [v2] at h1
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    exact congrArg Prod.snd h1)
  obtain ⟨h1, s1, hs1, hhit1⟩ := W0Rep_hit_socle v1 hv1
  obtain ⟨h2, s2, hs2, hhit2⟩ := W0Rep_hit_socle v2 hv2
  have he1 : e (s1 • ![0, 0, 0, 1]) = (B.ρ h1 b0, 0) := by
    rw [← hhit1, he]
    dsimp only [v1]
    rw [LinearEquiv.apply_symm_apply]
    change (B.ρ h1 b0, C.ρ h1 0) = (B.ρ h1 b0, 0)
    rw [map_zero]
  have he2 : e (s2 • ![0, 0, 0, 1]) = (0, C.ρ h2 c0) := by
    rw [← hhit2, he]
    dsimp only [v2]
    rw [LinearEquiv.apply_symm_apply]
    change (B.ρ h2 0, C.ρ h2 c0) = (0, C.ρ h2 c0)
    rw [map_zero]
  have hsnd : (e ![0, 0, 0, 1]).2 = 0 := by
    have h1 := congrArg Prod.snd he1
    rw [map_smul] at h1
    change s1 • (e ![0, 0, 0, 1]).2 = 0 at h1
    exact (smul_eq_zero.mp h1).resolve_left hs1
  have hfst : (e ![0, 0, 0, 1]).1 = 0 := by
    have h1 := congrArg Prod.fst he2
    rw [map_smul] at h1
    change s2 • (e ![0, 0, 0, 1]).1 = 0 at h1
    exact (smul_eq_zero.mp h1).resolve_left hs2
  have he0 : e ![0, 0, 0, 1] = 0 := Prod.ext hfst hsnd
  have hzero : (![0, 0, 0, 1] : W0Space) = 0 := e.injective (he0.trans (map_zero e).symm)
  have h3 := congrFun hzero 3
  change (1 : K) = 0 at h3
  exact one_ne_zero h3

lemma W0Rep_not_iso_dual : ¬ W0Rep.Iso W0Rep.dual := by
  rintro ⟨e, he⟩
  have he_symm : ∀ (h : H) (f : W0Rep.dual.V),
      e.symm (W0Rep.dual.ρ h f) = W0Rep.ρ h (e.symm f) := by
    intro h f
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
  let f0 : W0Rep.dual.V := psiW0
  have hfx : W0Rep.dual.ρ hx f0 = 0 := by
    apply LinearMap.ext; intro v
    change psiW0 (W0Rep.ρ (HopfAlgebra.antipode K hx) v) = 0
    rw [antipode_hx, W0Rep_hx]; rfl
  have hfy : W0Rep.dual.ρ hy f0 = 0 := by
    apply LinearMap.ext; intro v
    change psiW0 (W0Rep.ρ (HopfAlgebra.antipode K hy) v) = 0
    rw [antipode_hy, W0Rep_hy]; rfl
  have hfg : W0Rep.dual.ρ hg f0 = f0 := by
    apply LinearMap.ext; intro v
    change psiW0 (W0Rep.ρ (HopfAlgebra.antipode K hg) v) = psiW0 v
    rw [W0Rep_antipode_hg]; rfl
  let v : W0Space := e.symm f0
  have hvx : W0Rep.ρ hx v = 0 := by
    rw [← he_symm, hfx, map_zero]
  have hvy : W0Rep.ρ hy v = 0 := by
    rw [← he_symm, hfy, map_zero]
  have hvg : W0Rep.ρ hg v = v := by
    rw [← he_symm, hfg]
  rw [W0Rep_hx] at hvx
  rw [W0Rep_hy] at hvy
  rw [W0Rep_hg] at hvg
  have h0 : v 0 = 0 := congrFun hvx 1
  have h2 : v 2 = 0 := congrFun hvx 3
  have h1 : v 1 = 0 := congrFun hvy 3
  have h3 : v 3 = 0 := by
    have := congrFun hvg 3
    simp only [Matrix.cons_val] at this
    have hmul : (omega + 1) * v 3 = 0 := by
      calc
        (omega + 1) * v 3 = omega * v 3 + v 3 := by ring
        _ = v 3 + v 3 := by rw [this]
        _ = 0 := K_add_self _
    have hne : omega + 1 ≠ 0 := by
      intro h
      apply omega_ne_one
      calc
        omega = (omega + 1) + 1 := by rw [add_assoc, K_add_self, add_zero]
        _ = 0 + 1 := by rw [h]
        _ = 1 := zero_add 1
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hv0 : v = 0 := by ext i; fin_cases i <;> assumption
  have hf0 : f0 = 0 := by
    have h := congrArg e hv0
    dsimp only [v] at h
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h
  have h10 : (psiW0 : Module.Dual K W0Space) ![1, 0, 0, 0] = 0 :=
    LinearMap.congr_fun hf0 ![1, 0, 0, 0]
  change (1 : K) = 0 at h10
  exact one_ne_zero h10

lemma main_false : ¬ (type_of% @OMA.S_mo_497679.main) := by
  intro hmain
  have hiso : W0Rep.Iso W0Rep.dual :=
    hmain K H VRep W0Rep URep VRep_isSimple W0Rep_isIndecomposable
      equivW equivW_isHom evalPhi evalPhi_ne_zero evalPhi_isHom
      ⟨psiW0, psiW0_isHom, evalPhi_factors⟩
  exact W0Rep_not_iso_dual hiso

end OMA.P_mo_497679

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497679.main) :=
  OMA.P_mo_497679.main_false
