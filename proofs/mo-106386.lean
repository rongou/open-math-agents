import OMAStatements.S_mo_106386

/-!
# Proof for mo-106386: Can the Bockstein spectral sequence be used to compute cohomology rings?

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) of
`OMA.S_mo_106386.main`.
-/

namespace OMA.P_mo_106386

open OMA.S_mo_106386

/-! ## Section 1: Modular arithmetic on `Fin m` and `fScale` -/

private lemma fAdd_assoc {m : Nat} (a b c : Fin m) :
    fAdd (fAdd a b) c = fAdd a (fAdd b c) := by
  apply Fin.ext
  change ((a.val + b.val) % m + c.val) % m = (a.val + (b.val + c.val) % m) % m
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma fAdd_comm {m : Nat} (a b : Fin m) : fAdd a b = fAdd b a := by
  apply Fin.ext
  change (a.val + b.val) % m = (b.val + a.val) % m
  rw [Nat.add_comm]

private lemma fZero_add {m : Nat} (hm : 0 < m) (a : Fin m) : fAdd (fZero m hm) a = a := by
  apply Fin.ext
  change (0 + a.val) % m = a.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]

private lemma fAdd_zero {m : Nat} (hm : 0 < m) (a : Fin m) : fAdd a (fZero m hm) = a := by
  rw [fAdd_comm, fZero_add]

private lemma fAdd_left_neg {m : Nat} (hm : 0 < m) (a : Fin m) :
    fAdd (fNeg a) a = fZero m hm := by
  apply Fin.ext
  change ((m - a.val) % m + a.val) % m = 0
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

private lemma fNeg_zero {m : Nat} (hm : 0 < m) : fNeg (fZero m hm) = fZero m hm := by
  apply Fin.ext
  change (m - 0) % m = 0
  rw [Nat.sub_zero, Nat.mod_self]

private lemma fMul_comm {m : Nat} (a b : Fin m) : fMul a b = fMul b a := by
  apply Fin.ext
  change (a.val * b.val) % m = (b.val * a.val) % m
  rw [Nat.mul_comm]

private lemma fMul_assoc {m : Nat} (a b c : Fin m) :
    fMul (fMul a b) c = fMul a (fMul b c) := by
  apply Fin.ext
  change ((a.val * b.val) % m * c.val) % m = (a.val * ((b.val * c.val) % m)) % m
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private lemma fOne_mul {m : Nat} (hm : 2 ≤ m) (a : Fin m) : fMul (fOne m hm) a = a := by
  apply Fin.ext
  change (1 * a.val) % m = a.val
  rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]

private lemma fMul_one {m : Nat} (hm : 2 ≤ m) (a : Fin m) : fMul a (fOne m hm) = a := by
  rw [fMul_comm, fOne_mul]

private lemma fZero_mul {m : Nat} (hm : 0 < m) (a : Fin m) : fMul (fZero m hm) a = fZero m hm := by
  apply Fin.ext
  change (0 * a.val) % m = 0
  rw [Nat.zero_mul, Nat.zero_mod]

private lemma fMul_zero {m : Nat} (hm : 0 < m) (a : Fin m) : fMul a (fZero m hm) = fZero m hm := by
  rw [fMul_comm, fZero_mul]

private lemma fLeft_distrib {m : Nat} (a b c : Fin m) :
    fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) := by
  apply Fin.ext
  change (a.val * ((b.val + c.val) % m)) % m = ((a.val * b.val) % m + (a.val * c.val) % m) % m
  rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

private lemma fRight_distrib {m : Nat} (a b c : Fin m) :
    fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
  rw [fMul_comm, fLeft_distrib, fMul_comm c a, fMul_comm c b]

private lemma toNat_emod_add {m : Nat} (hm : 0 < m) (x y : Int) :
    ((x + y) % (m : Int)).toNat = ((x % (m : Int)).toNat + (y % (m : Int)).toNat) % m := by
  have hmne : (m : Int) ≠ 0 := by omega
  have h1 : 0 ≤ x % (m : Int) := Int.emod_nonneg x hmne
  have h2 : 0 ≤ y % (m : Int) := Int.emod_nonneg y hmne
  have h3 : 0 ≤ (x + y) % (m : Int) := Int.emod_nonneg (x + y) hmne
  have hmod : (x + y) % (m : Int) = (x % (m : Int) + y % (m : Int)) % (m : Int) := Int.add_emod x y m
  have hcast : ((x % (m : Int)).toNat + (y % (m : Int)).toNat : Int) =
      x % (m : Int) + y % (m : Int) := by omega
  have hnat : ((((x % (m : Int)).toNat + (y % (m : Int)).toNat) % m : Nat) : Int) =
      (x + y) % (m : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, hcast, ← hmod]
  omega

private lemma toNat_emod_mul {m : Nat} (hm : 0 < m) (x y : Int) :
    ((x * y) % (m : Int)).toNat = ((x % (m : Int)).toNat * (y % (m : Int)).toNat) % m := by
  have hmne : (m : Int) ≠ 0 := by omega
  have h1 : 0 ≤ x % (m : Int) := Int.emod_nonneg x hmne
  have h2 : 0 ≤ y % (m : Int) := Int.emod_nonneg y hmne
  have h3 : 0 ≤ (x * y) % (m : Int) := Int.emod_nonneg (x * y) hmne
  have hmod : (x * y) % (m : Int) = (x % (m : Int) * (y % (m : Int))) % (m : Int) := Int.mul_emod x y m
  have hcast : (((x % (m : Int)).toNat * (y % (m : Int)).toNat : Nat) : Int) =
      x % (m : Int) * (y % (m : Int)) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  have hnat : ((((x % (m : Int)).toNat * (y % (m : Int)).toNat) % m : Nat) : Int) =
      (x * y) % (m : Int) := by
    rw [Int.natCast_emod, hcast, ← hmod]
  omega

private lemma fScale_one {m : Nat} (hm : 2 ≤ m) (a : Fin m) :
    fScale (Nat.lt_of_lt_of_le (by decide) hm) (1 : Int) a = a := by
  apply Fin.ext
  change (((1 : Int) % (m : Int)).toNat * a.val) % m = a.val
  have h1 : (1 : Int) % (m : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]
  change (1 * a.val) % m = a.val
  rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]

private lemma fScale_add_left {m : Nat} (hm : 0 < m) (x y : Int) (a : Fin m) :
    fScale hm (Int.add x y) a = fAdd (fScale hm x a) (fScale hm y a) := by
  apply Fin.ext
  change (((x + y) % (m : Int)).toNat * a.val) % m =
    (((x % (m : Int)).toNat * a.val) % m + ((y % (m : Int)).toNat * a.val) % m) % m
  rw [toNat_emod_add hm, Nat.mod_mul_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mul]

private lemma fScale_add_right {m : Nat} (hm : 0 < m) (k : Int) (a b : Fin m) :
    fScale hm k (fAdd a b) = fAdd (fScale hm k a) (fScale hm k b) := by
  apply Fin.ext
  change ((k % (m : Int)).toNat * ((a.val + b.val) % m)) % m =
    (((k % (m : Int)).toNat * a.val) % m + ((k % (m : Int)).toNat * b.val) % m) % m
  rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

private lemma fScale_mul_left {m : Nat} (hm : 0 < m) (x y : Int) (a : Fin m) :
    fScale hm (Int.mul x y) a = fScale hm x (fScale hm y a) := by
  apply Fin.ext
  change (((x * y) % (m : Int)).toNat * a.val) % m =
    ((x % (m : Int)).toNat * (((y % (m : Int)).toNat * a.val) % m)) % m
  rw [toNat_emod_mul hm, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private lemma fScale_fMul_left {m : Nat} (hm : 0 < m) (k : Int) (a b : Fin m) :
    fScale hm k (fMul a b) = fMul (fScale hm k a) b := by
  apply Fin.ext
  change ((k % (m : Int)).toNat * ((a.val * b.val) % m)) % m =
    ((((k % (m : Int)).toNat * a.val) % m) * b.val) % m
  rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]

private lemma fScale_fMul_right {m : Nat} (hm : 0 < m) (k : Int) (a b : Fin m) :
    fScale hm k (fMul a b) = fMul a (fScale hm k b) := by
  rw [fMul_comm, fScale_fMul_left, fMul_comm]

private lemma iterAdd_fAdd {m : Nat} (hm : 0 < m) (k : Nat) (a : Fin m) :
    iterAdd (fZero m hm) fAdd k a = ⟨(k * a.val) % m, Nat.mod_lt _ hm⟩ := by
  induction k with
  | zero =>
      apply Fin.ext
      change 0 = (0 * a.val) % m
      rw [Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
      apply Fin.ext
      change ((iterAdd (fZero m hm) fAdd k a).val + a.val) % m = ((k + 1) * a.val) % m
      rw [ih, Nat.mod_add_mod, Nat.succ_mul]

/-! ## Section 2: Concrete graded-commutative ring `mkEvenRing m hm c` -/

private lemma evenZero_add {m : Nat} (hm : 0 < m) :
    ∀ (n : Nat) (x : EvenComp m n), evenAdd m (evenZero m hm n) x = x
  | 0, x => Int.zero_add x
  | 2, x => fZero_add hm x
  | 4, x => fZero_add hm x
  | 1, PUnit.unit => rfl
  | 3, PUnit.unit => rfl
  | _ + 5, PUnit.unit => rfl

private lemma evenComp_punit_eq {m n : Nat} (hn : 5 ≤ n) (x y : EvenComp m n) : x = y := by
  match n with
  | k + 5 => cases x; cases y; rfl

private lemma evenMul_eq_zero_of_ge5 {m : Nat} (hm : 0 < m) (c : Fin m)
    {k l : Nat} (hge : 5 ≤ k + l) (x : EvenComp m k) (y : EvenComp m l) :
    evenMul m hm c x y = evenZero m hm (k + l) :=
  evenComp_punit_eq hge _ _

private def mkEvenRing (m : Nat) (hm : 2 ≤ m) (c : Fin m) : GradedCommRing where
  Comp := EvenComp m
  zero := evenZero m (Nat.lt_of_lt_of_le (by decide) hm)
  add := evenAdd m
  neg := evenNeg m
  one := (1 : Int)
  mul := evenMul m (Nat.lt_of_lt_of_le (by decide) hm) c
  add_assoc := by
    intro n x y z
    match n with
    | 0 => exact Int.add_assoc x y z
    | 2 => exact fAdd_assoc x y z
    | 4 => exact fAdd_assoc x y z
    | 1 | 3 | _ + 5 => rfl
  add_comm := by
    intro n x y
    match n with
    | 0 => exact Int.add_comm x y
    | 2 => exact fAdd_comm x y
    | 4 => exact fAdd_comm x y
    | 1 | 3 | _ + 5 => rfl
  zero_add := fun {n} x => evenZero_add (Nat.lt_of_lt_of_le (by decide) hm) n x
  add_left_neg := by
    intro n x
    have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
    match n with
    | 0 => exact Int.add_left_neg x
    | 2 => exact fAdd_left_neg hm0 x
    | 4 => exact fAdd_left_neg hm0 x
    | 1 | 3 | _ + 5 => rfl
  left_distrib := by
    intro k l x y z
    have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
    match k, l with
    | 0, 0 => exact Int.mul_add x y z
    | 0, 2 => exact fScale_add_right hm0 x y z
    | 0, 4 => exact fScale_add_right hm0 x y z
    | 2, 0 => exact fScale_add_left hm0 y z x
    | 4, 0 => exact fScale_add_left hm0 y z x
    | 2, 2 =>
        let x' : Fin m := x
        let y' : Fin m := y
        let z' : Fin m := z
        change fMul c (fMul x' (fAdd y' z')) = fAdd (fMul c (fMul x' y')) (fMul c (fMul x' z'))
        rw [fLeft_distrib, fLeft_distrib]
    | 0, 1 | 0, 3 | 1, 0 | 1, 2 | 2, 1 | 3, 0 => rfl
    | 1, 1 | 1, 3 | 3, 1 => exact (fZero_add hm0 _).symm
    | 0, _ + 5 | 1, _ + 4 | 2, _ + 3 | 3, _ + 2 | 4, _ + 1 | _ + 5, _ =>
        exact evenComp_punit_eq (by omega) _ _
  right_distrib := by
    intro k l x y z
    have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
    match k, l with
    | 0, 0 => exact Int.add_mul x y z
    | 0, 2 => exact fScale_add_left hm0 x y z
    | 0, 4 => exact fScale_add_left hm0 x y z
    | 2, 0 => exact fScale_add_right hm0 z x y
    | 4, 0 => exact fScale_add_right hm0 z x y
    | 2, 2 =>
        let x' : Fin m := x
        let y' : Fin m := y
        let z' : Fin m := z
        change fMul c (fMul (fAdd x' y') z') = fAdd (fMul c (fMul x' z')) (fMul c (fMul y' z'))
        rw [fRight_distrib, fLeft_distrib]
    | 0, 1 | 0, 3 | 1, 0 | 1, 2 | 2, 1 | 3, 0 => rfl
    | 1, 1 | 1, 3 | 3, 1 => exact (fZero_add hm0 _).symm
    | 0, _ + 5 | 1, _ + 4 | 2, _ + 3 | 3, _ + 2 | 4, _ + 1 | _ + 5, _ =>
        exact evenComp_punit_eq (by omega) _ _
  one_mul := by
    intro n x
    match n with
    | 0 => exact Int.one_mul x
    | 2 => exact fScale_one hm x
    | 4 => exact fScale_one hm x
    | 1 => cases x; rfl
    | 3 => cases x; rfl
    | k + 5 =>
        cases x
        exact evenComp_punit_eq (by omega) _ _
  mul_one := by
    intro n x
    match n with
    | 0 => exact Int.mul_one x
    | 2 => exact fScale_one hm x
    | 4 => exact fScale_one hm x
    | 1 => cases x; rfl
    | 3 => cases x; rfl
    | k + 5 =>
        cases x
        exact evenComp_punit_eq (by omega) _ _
  mul_assoc := by
    intro k l r x y z
    have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
    match k, l, r with
    | 0, 0, 0 => exact Int.mul_assoc x y z
    | 0, 0, 2 => exact fScale_mul_left hm0 x y z
    | 0, 0, 4 => exact fScale_mul_left hm0 x y z
    | 0, 2, 0 | 0, 4, 0 =>
        let x' : Int := x
        let y' : Fin m := y
        let z' : Int := z
        change fScale hm0 z' (fScale hm0 x' y') = fScale hm0 x' (fScale hm0 z' y')
        rw [← fScale_mul_left hm0, ← fScale_mul_left hm0]
        exact congrArg (fun k => fScale hm0 k y') (Int.mul_comm z' x')
    | 2, 0, 0 | 4, 0, 0 =>
        let x' : Fin m := x
        let y' : Int := y
        let z' : Int := z
        change fScale hm0 z' (fScale hm0 y' x') = fScale hm0 (Int.mul y' z') x'
        rw [← fScale_mul_left hm0]
        exact congrArg (fun k => fScale hm0 k x') (Int.mul_comm z' y')
    | 0, 2, 2 =>
        let x' : Int := x
        let y' : Fin m := y
        let z' : Fin m := z
        change fMul c (fMul (fScale hm0 x' y') z') = fScale hm0 x' (fMul c (fMul y' z'))
        rw [fScale_fMul_right hm0, fScale_fMul_left hm0]
    | 2, 0, 2 =>
        let x' : Fin m := x
        let y' : Int := y
        let z' : Fin m := z
        change fMul c (fMul (fScale hm0 y' x') z') = fMul c (fMul x' (fScale hm0 y' z'))
        rw [← fScale_fMul_left hm0, fScale_fMul_right hm0]
    | 2, 2, 0 =>
        let x' : Fin m := x
        let y' : Fin m := y
        let z' : Int := z
        change fScale hm0 z' (fMul c (fMul x' y')) = fMul c (fMul x' (fScale hm0 z' y'))
        rw [fScale_fMul_right hm0, fScale_fMul_right hm0]
    | 0, 0, 1 | 0, 0, 3 | 0, 1, 0 | 0, 3, 0 | 1, 0, 0 | 3, 0, 0
    | 0, 1, 2 | 0, 2, 1 | 1, 0, 2 | 1, 2, 0 | 2, 0, 1 | 2, 1, 0
    | 1, 1, 1 | 1, 0, 1 | 1, 0, 3 | 3, 0, 1 | 1, 2, 1 => rfl
    | 0, 1, 1 | 0, 1, 3 | 0, 3, 1 =>
        let x' : Int := x
        apply Fin.ext
        change 0 = ((x' % (m : Int)).toNat * 0) % m
        rw [Nat.mul_zero, Nat.zero_mod]
    | 1, 1, 0 | 1, 3, 0 | 3, 1, 0 =>
        let z' : Int := z
        apply Fin.ext
        change ((z' % (m : Int)).toNat * 0) % m = 0
        rw [Nat.mul_zero, Nat.zero_mod]
    | 1, 1, 2 =>
        let z' : Fin m := z
        change fMul c (fMul (fZero m hm0) z') = fZero m hm0
        rw [fZero_mul hm0, fMul_zero hm0]
    | 2, 1, 1 =>
        let x' : Fin m := x
        change fZero m hm0 = fMul c (fMul x' (fZero m hm0))
        rw [fMul_zero hm0, fMul_zero hm0]
    | 0, 0, _ + 5 | 0, 1, _ + 4 | 0, 2, _ + 3 | 0, 3, _ + 2 | 0, 4, _ + 1 | 0, _ + 5, _
    | 1, 0, _ + 4 | 1, 1, _ + 3 | 1, 2, _ + 2 | 1, 3, _ + 1 | 1, _ + 4, _
    | 2, 0, _ + 3 | 2, 1, _ + 2 | 2, 2, _ + 1 | 2, _ + 3, _
    | 3, 0, _ + 2 | 3, 1, _ + 1 | 3, _ + 2, _
    | 4, 0, _ + 1 | 4, _ + 1, _
    | _ + 5, _, _ =>
        exact evenComp_punit_eq (by omega) _ _
  mul_comm := by
    intro k l x y
    have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
    match k, l with
    | 0, 0 => exact Int.mul_comm x y
    | 0, 2 | 2, 0 | 0, 4 | 4, 0 => rfl
    | 2, 2 =>
        change fMul c (fMul x y) = fMul c (fMul y x)
        rw [fMul_comm x y]
    | 0, 1 | 1, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 => rfl
    | 1, 1 | 1, 3 | 3, 1 => exact (fNeg_zero hm0).symm
    | 0, _ + 5 | 1, _ + 4 | 2, _ + 3 | 3, _ + 2 | 4, _ + 1 | _ + 5, _ =>
        exact evenComp_punit_eq (by omega) _ _

private lemma mkEvenRing_exponent (m : Nat) (hm : 2 ≤ m) (c : Fin m) :
    HasPosExponent m (mkEvenRing m hm c) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  intro n hn x
  match n with
  | 0 => exact absurd hn (by decide)
  | 2 =>
      change iterAdd (fZero m hm0) fAdd m x = fZero m hm0
      rw [iterAdd_fAdd hm0 m x]
      exact Fin.ext (Nat.mul_mod_right m x.val)
  | 4 =>
      change iterAdd (fZero m hm0) fAdd m x = fZero m hm0
      rw [iterAdd_fAdd hm0 m x]
      exact Fin.ext (Nat.mul_mod_right m x.val)
  | 1 | 3 | _ + 5 => rfl

private lemma mkEvenRing_not_exp_p (p : Nat) (hp : 2 ≤ p) (c : Fin (p * p)) :
    ¬ HasPosExponent p (mkEvenRing (p * p) (by
      have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
      exact Nat.le_trans hp (Nat.le_mul_of_pos_right p hp0)) c) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
  have hpp2 : 2 ≤ p * p := Nat.le_trans hp (Nat.le_mul_of_pos_right p hp0)
  have hpp0 : 0 < p * p := Nat.mul_pos hp0 hp0
  have hplt : p < p * p := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hp0)
    (by rw [← Nat.two_mul]; exact Nat.mul_le_mul_right p hp)
  intro hexp
  have h2 := hexp 2 (by decide) (fOne (p * p) hpp2)
  change iterAdd (fZero (p * p) hpp0) fAdd p (fOne (p * p) hpp2) = fZero (p * p) hpp0 at h2
  rw [iterAdd_fAdd hpp0 p (fOne (p * p) hpp2)] at h2
  have hv := congrArg Fin.val h2
  change (p * 1) % (p * p) = 0 at hv
  rw [Nat.mul_one, Nat.mod_eq_of_lt hplt] at hv
  omega

/-! ## Section 3: Concrete Bockstein DGA pages `mkBssRing`, `mkBssPage1`, `mkBssPage2` -/

private def bssNeg (p : Nat) : ∀ {n}, BssComp p n → BssComp p n
  | 0, x => fNeg x
  | 1, x => fNeg x
  | 2, x => fNeg x
  | 3, x => fNeg x
  | 4, x => fNeg x
  | _ + 5, _ => PUnit.unit

private lemma bssComp_punit_eq {p n : Nat} (hn : 5 ≤ n) (x y : BssComp p n) : x = y := by
  match n with
  | k + 5 => cases x; cases y; rfl

private def mkBssRing (p : Nat) (hp : 2 ≤ p) : GradedCommRing where
  Comp := BssComp p
  zero := bssZero p (Nat.lt_of_lt_of_le (by decide) hp)
  add := bssAdd p
  neg := bssNeg p
  one := fOne p hp
  mul := bssMul p (Nat.lt_of_lt_of_le (by decide) hp)
  add_assoc := by
    intro n x y z
    match n with
    | 0 | 1 | 2 | 3 | 4 => exact fAdd_assoc x y z
    | _ + 5 => rfl
  add_comm := by
    intro n x y
    match n with
    | 0 | 1 | 2 | 3 | 4 => exact fAdd_comm x y
    | _ + 5 => rfl
  zero_add := by
    intro n x
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    match n with
    | 0 | 1 | 2 | 3 | 4 => exact fZero_add hp0 x
    | _ + 5 => cases x; rfl
  add_left_neg := by
    intro n x
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    match n with
    | 0 | 1 | 2 | 3 | 4 => exact fAdd_left_neg hp0 x
    | _ + 5 => rfl
  left_distrib := by
    intro m n x y z
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    match m, n with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 => exact fLeft_distrib x y z
    | 1, 0 | 2, 0 | 3, 0 | 4, 0 => exact fLeft_distrib x y z
    | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 2, 2 | 3, 1 => exact (fZero_add hp0 _).symm
    | 0, _ + 5 | 1, _ + 4 | 2, _ + 3 | 3, _ + 2 | 4, _ + 1 | _ + 5, _ =>
        exact bssComp_punit_eq (by omega) _ _
  right_distrib := by
    intro m n x y z
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    match m, n with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 => exact fRight_distrib x y z
    | 1, 0 | 2, 0 | 3, 0 | 4, 0 => exact fRight_distrib x y z
    | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 2, 2 | 3, 1 => exact (fZero_add hp0 _).symm
    | 0, _ + 5 | 1, _ + 4 | 2, _ + 3 | 3, _ + 2 | 4, _ + 1 | _ + 5, _ =>
        exact bssComp_punit_eq (by omega) _ _
  one_mul := by
    intro n x
    match n with
    | 0 | 1 | 2 | 3 | 4 => exact fOne_mul hp x
    | _ + 5 => cases x; exact bssComp_punit_eq (by omega) _ _
  mul_one := by
    intro n x
    match n with
    | 0 | 1 | 2 | 3 | 4 => exact fMul_one hp x
    | _ + 5 => cases x; exact bssComp_punit_eq (by omega) _ _
  mul_assoc := by
    intro k m n x y z
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    match k, m, n with
    | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 | 0, 0, 4
    | 0, 1, 0 | 0, 2, 0 | 0, 3, 0 | 0, 4, 0
    | 1, 0, 0 | 2, 0, 0 | 3, 0, 0 | 4, 0, 0 => exact fMul_assoc x y z
    | 0, 1, 1 | 0, 1, 2 | 0, 1, 3 | 0, 2, 1 | 0, 2, 2 | 0, 3, 1 =>
        exact (fMul_zero hp0 x).symm
    | 1, 0, 1 | 1, 0, 2 | 1, 0, 3 | 2, 0, 1 | 2, 0, 2 | 3, 0, 1 => rfl
    | 1, 1, 0 | 1, 2, 0 | 1, 3, 0 | 2, 1, 0 | 2, 2, 0 | 3, 1, 0 =>
        exact fZero_mul hp0 z
    | 1, 1, 1 | 1, 1, 2 | 1, 2, 1 | 2, 1, 1 => rfl
    | 0, 0, _ + 5 | 0, 1, _ + 4 | 0, 2, _ + 3 | 0, 3, _ + 2 | 0, 4, _ + 1 | 0, _ + 5, _
    | 1, 0, _ + 4 | 1, 1, _ + 3 | 1, 2, _ + 2 | 1, 3, _ + 1 | 1, _ + 4, _
    | 2, 0, _ + 3 | 2, 1, _ + 2 | 2, 2, _ + 1 | 2, _ + 3, _
    | 3, 0, _ + 2 | 3, 1, _ + 1 | 3, _ + 2, _
    | 4, 0, _ + 1 | 4, _ + 1, _
    | _ + 5, _, _ =>
        exact bssComp_punit_eq (by omega) _ _
  mul_comm := by
    intro m n x y
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    match m, n with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 2, 0 | 3, 0 | 4, 0 =>
        exact fMul_comm x y
    | 1, 2 | 2, 1 | 2, 2 => rfl
    | 1, 1 | 1, 3 | 3, 1 => exact (fNeg_zero hp0).symm
    | 0, _ + 5 | 1, _ + 4 | 2, _ + 3 | 3, _ + 2 | 4, _ + 1 | _ + 5, _ =>
        exact bssComp_punit_eq (by omega) _ _

private def mkBssPage1 (p : Nat) (hp : 2 ≤ p) : BocksteinPage where
  ring := mkBssRing p hp
  diff := fun n _ => bssZero p (Nat.lt_of_lt_of_le (by decide) hp) (n + 1)
  diff_zero := fun _ => rfl
  diff_add := by
    intro n _ _
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    match n with
    | 0 | 1 | 2 | 3 => exact (fZero_add hp0 _).symm
    | _ + 4 => rfl
  diff_sq := fun _ => rfl
  leibniz := by
    intro m n x y
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    match m, n with
    | 0, 0 =>
        let x' : Fin p := x
        let y' : Fin p := y
        change fZero p hp0 = fAdd (fMul (fZero p hp0) y') (fMul x' (fZero p hp0))
        rw [fZero_mul hp0, fMul_zero hp0, fZero_add hp0]
    | 0, 1 | 0, 2 | 0, 3 =>
        let x' : Fin p := x
        change fZero p hp0 = fAdd (fZero p hp0) (fMul x' (fZero p hp0))
        rw [fMul_zero hp0, fZero_add hp0]
    | 1, 0 | 3, 0 =>
        let y' : Fin p := y
        change fZero p hp0 = fAdd (fMul (fZero p hp0) y') (fNeg (fZero p hp0))
        rw [fZero_mul hp0, fNeg_zero hp0, fZero_add hp0]
    | 2, 0 =>
        let y' : Fin p := y
        change fZero p hp0 = fAdd (fMul (fZero p hp0) y') (fZero p hp0)
        rw [fZero_mul hp0, fZero_add hp0]
    | 1, 1 | 1, 2 =>
        change fZero p hp0 = fAdd (fZero p hp0) (fNeg (fZero p hp0))
        rw [fNeg_zero hp0, fZero_add hp0]
    | 2, 1 =>
        change fZero p hp0 = fAdd (fZero p hp0) (fZero p hp0)
        rw [fZero_add hp0]
    | 0, _ + 4 | 1, _ + 3 | 2, _ + 2 | 3, _ + 1 | _ + 4, _ =>
        exact bssComp_punit_eq (by omega) _ _

private def mkBssPage2 (p : Nat) (hp : 2 ≤ p) : BocksteinPage where
  ring := mkBssRing p hp
  diff := bssDiff2 p (Nat.lt_of_lt_of_le (by decide) hp)
  diff_zero := by
    intro n
    match n with
    | 0 | 1 | 2 | 3 | _ + 4 => rfl
  diff_add := by
    intro n x y
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    match n with
    | 0 | 2 => exact (fZero_add hp0 _).symm
    | 1 | 3 | _ + 4 => rfl
  diff_sq := by
    intro n x
    match n with
    | 0 | 1 | 2 | _ + 3 => rfl
  leibniz := by
    intro m n x y
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    match m, n with
    | 0, 0 =>
        let x' : Fin p := x
        let y' : Fin p := y
        change fZero p hp0 = fAdd (fMul (fZero p hp0) y') (fMul x' (fZero p hp0))
        rw [fZero_mul hp0, fMul_zero hp0, fZero_add hp0]
    | 0, 1 =>
        change fMul x y = fAdd (fZero p hp0) (fMul x y)
        rw [fZero_add hp0]
    | 0, 2 =>
        let x' : Fin p := x
        change fZero p hp0 = fAdd (fZero p hp0) (fMul x' (fZero p hp0))
        rw [fMul_zero hp0, fZero_add hp0]
    | 0, 3 =>
        change fMul x y = fAdd (fZero p hp0) (fMul x y)
        rw [fZero_add hp0]
    | 1, 0 =>
        change fMul x y = fAdd (fMul x y) (fNeg (fZero p hp0))
        rw [fNeg_zero hp0, fAdd_zero hp0]
    | 2, 0 =>
        let y' : Fin p := y
        change fZero p hp0 = fAdd (fMul (fZero p hp0) y') (fZero p hp0)
        rw [fZero_mul hp0, fZero_add hp0]
    | 3, 0 =>
        change fMul x y = fAdd (fMul x y) (fNeg (fZero p hp0))
        rw [fNeg_zero hp0, fAdd_zero hp0]
    | 1, 1 | 1, 2 =>
        change fZero p hp0 = fAdd (fZero p hp0) (fNeg (fZero p hp0))
        rw [fNeg_zero hp0, fZero_add hp0]
    | 2, 1 =>
        change fZero p hp0 = fAdd (fZero p hp0) (fZero p hp0)
        rw [fZero_add hp0]
    | 0, _ + 4 | 1, _ + 3 | 2, _ + 2 | 3, _ + 1 | _ + 4, _ =>
        exact bssComp_punit_eq (by omega) _ _

private lemma mkBssPage2_exact (p : Nat) (hp : 2 ≤ p) : IsExactPos (mkBssPage2 p hp) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
  intro n x hx
  match n with
  | 0 => exact ⟨fZero p hp0, hx.symm⟩
  | 1 => exact ⟨x, rfl⟩
  | 2 => exact ⟨fZero p hp0, hx.symm⟩
  | 3 => exact ⟨x, rfl⟩
  | _ + 4 => cases x; exact ⟨bssZero p hp0 _, rfl⟩

/-! ## Section 4: Canonical mod-`p` reduction ring homomorphism -/

private lemma mod_p_of_mod_pp {p : Nat} (a : Nat) : (a % (p * p)) % p = a % p := by
  exact Nat.mod_mod_of_dvd a ⟨p, rfl⟩

private lemma int_mod_p_of_mod_pp {p : Nat} (hp : 0 < p) (k : Int) :
    ((k % ((p * p : Nat) : Int)).toNat) % p = (k % (p : Int)).toNat := by
  have hpp : 0 < p * p := Nat.mul_pos hp hp
  have hge1 : 0 ≤ k % ((p * p : Nat) : Int) := Int.emod_nonneg k (by omega)
  have hge2 : 0 ≤ k % (p : Int) := Int.emod_nonneg k (by omega)
  have hlt2 : k % (p : Int) < (p : Int) := Int.emod_lt_of_pos k (by omega)
  have hdvd : (p : Int) ∣ ((p * p : Nat) : Int) := ⟨(p : Int), by rw [Int.natCast_mul]⟩
  have hmod : (k % ((p * p : Nat) : Int)) % (p : Int) = k % (p : Int) :=
    Int.emod_emod_of_dvd k hdvd
  have hcast : ((((k % ((p * p : Nat) : Int)).toNat % p) : Nat) : Int) = k % (p : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hge1, hmod]
  omega

private def mkModPHom (p : Nat) (hp : 2 ≤ p) (c : Fin (p * p)) (hc : c.val % p = 0) :
    GradedRingHom
      (mkEvenRing (p * p) (Nat.le_trans hp (Nat.le_mul_of_pos_right p (Nat.lt_of_lt_of_le (by decide) hp))) c)
      (mkBssRing p hp) where
  toFun := modPReduction p (Nat.lt_of_lt_of_le (by decide) hp)
  map_zero := by
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    intro n
    match n with
    | 0 =>
        apply Fin.ext
        change ((0 : Int) % (p : Int)).toNat = 0
        rw [Int.zero_emod]; rfl
    | 2 | 4 =>
        apply Fin.ext
        change 0 % p = 0
        exact Nat.zero_mod p
    | 1 | 3 | _ + 5 => rfl
  map_add := by
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    intro n x y
    match n with
    | 0 =>
        apply Fin.ext
        exact toNat_emod_add hp0 x y
    | 2 | 4 =>
        apply Fin.ext
        change ((x.val + y.val) % (p * p)) % p = (x.val % p + y.val % p) % p
        rw [mod_p_of_mod_pp, Nat.mod_add_mod, Nat.add_mod_mod]
    | 1 | 3 => exact (fZero_add hp0 _).symm
    | _ + 5 => rfl
  map_one := by
    apply Fin.ext
    change ((1 : Int) % (p : Int)).toNat = 1
    have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; rfl
  map_mul := by
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    intro k l x y
    match k, l with
    | 0, 0 =>
        apply Fin.ext
        exact toNat_emod_mul hp0 x y
    | 0, 2 | 0, 4 =>
        let x' : Int := x
        let y' : Fin (p * p) := y
        apply Fin.ext
        change (((x' % ((p * p : Nat) : Int)).toNat * y'.val) % (p * p)) % p =
          ((x' % (p : Int)).toNat * (y'.val % p)) % p
        rw [mod_p_of_mod_pp, Nat.mul_mod_mod, ← Nat.mod_mul_mod, int_mod_p_of_mod_pp hp0 x']
    | 2, 0 | 4, 0 =>
        let x' : Fin (p * p) := x
        let y' : Int := y
        apply Fin.ext
        change (((y' % ((p * p : Nat) : Int)).toNat * x'.val) % (p * p)) % p =
          ((x'.val % p) * (y' % (p : Int)).toNat) % p
        rw [mod_p_of_mod_pp, Nat.mul_comm _ x'.val, ← Nat.mul_mod_mod,
          int_mod_p_of_mod_pp hp0 y', ← Nat.mod_mul_mod]
    | 2, 2 =>
        apply Fin.ext
        change ((c.val * ((x.val * y.val) % (p * p))) % (p * p)) % p = 0
        rw [mod_p_of_mod_pp, ← Nat.mod_mul_mod, hc, Nat.zero_mul, Nat.zero_mod]
    | 0, 1 | 0, 3 =>
        exact (fMul_zero hp0 _).symm
    | 1, 0 | 3, 0 =>
        exact (fZero_mul hp0 _).symm
    | 1, 1 | 1, 2 | 1, 3 | 2, 1 | 3, 1 => rfl
    | 0, _ + 5 | 1, _ + 4 | 2, _ + 3 | 3, _ + 2 | 4, _ + 1 | _ + 5, _ =>
        exact bssComp_punit_eq (by omega) _ _

/-! ## Section 5: Parts 1, 2, 3 and final assembly -/

private lemma part1_counterexample :
    ∀ (p : Nat) (hp : 2 ≤ p),
      let hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
      let hpp : 0 < p * p := Nat.mul_pos hp0 hp0
      let hplt : p < p * p := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hp0)
        (by rw [← Nat.two_mul]; exact Nat.mul_le_mul_right p hp)
      ∃ (A₀ A₁ : GradedCommRing) (E₁ E₂ : BocksteinPage)
        (ρ₀ : GradedRingHom A₀ E₁.ring) (ρ₁ : GradedRingHom A₁ E₁.ring)
        (e₀ : ∀ n, A₀.Comp n ≃ EvenComp (p * p) n)
        (e₁ : ∀ n, A₁.Comp n ≃ EvenComp (p * p) n)
        (eE : ∀ n, E₁.ring.Comp n ≃ BssComp p n),
        e₀ 0 A₀.one = (1 : Int) ∧
        (∀ n, e₀ n (A₀.zero n) = evenZero (p * p) hpp n) ∧
        (∀ n (x y : A₀.Comp n), e₀ n (A₀.add x y) = evenAdd (p * p) (e₀ n x) (e₀ n y)) ∧
        (∀ k l (x : A₀.Comp k) (y : A₀.Comp l),
          e₀ (k + l) (A₀.mul x y) = evenMul (p * p) hpp (fZero (p * p) hpp) (e₀ k x) (e₀ l y)) ∧
        e₁ 0 A₁.one = (1 : Int) ∧
        (∀ n, e₁ n (A₁.zero n) = evenZero (p * p) hpp n) ∧
        (∀ n (x y : A₁.Comp n), e₁ n (A₁.add x y) = evenAdd (p * p) (e₁ n x) (e₁ n y)) ∧
        (∀ k l (x : A₁.Comp k) (y : A₁.Comp l),
          e₁ (k + l) (A₁.mul x y) = evenMul (p * p) hpp ⟨p, hplt⟩ (e₁ k x) (e₁ l y)) ∧
        HasPosExponent (p * p) A₀ ∧ ¬ HasPosExponent p A₀ ∧
        HasPosExponent (p * p) A₁ ∧ ¬ HasPosExponent p A₁ ∧
        E₂.ring = E₁.ring ∧
        (∀ n, eE n (E₁.ring.zero n) = bssZero p hp0 n) ∧
        (∀ n (x y : E₁.ring.Comp n), eE n (E₁.ring.add x y) = bssAdd p (eE n x) (eE n y)) ∧
        (∀ m n (x : E₁.ring.Comp m) (y : E₁.ring.Comp n),
          eE (m + n) (E₁.ring.mul x y) = bssMul p hp0 (eE m x) (eE n y)) ∧
        (∀ n (x : E₁.ring.Comp n), eE (n + 1) (E₁.diff n x) = bssZero p hp0 (n + 1)) ∧
        IsBssPageModel p hp0 (bssDiff2 p hp0) E₂ ∧
        IsExactPos E₂ ∧
        (∀ n (x : A₀.Comp n), eE n (ρ₀.toFun n x) = modPReduction p hp0 n (e₀ n x)) ∧
        (∀ n (y : A₁.Comp n), eE n (ρ₁.toFun n y) = modPReduction p hp0 n (e₁ n y)) ∧
        (∀ n (z : EvenComp (p * p) n), ρ₀.toFun n ((e₀ n).symm z) = ρ₁.toFun n ((e₁ n).symm z)) ∧
        (∀ x : A₀.Comp 2, A₀.mul x x = A₀.zero 4) ∧
        (∃ u : A₁.Comp 2, A₁.mul u u ≠ A₁.zero 4 ∧ ρ₁.toFun 4 (A₁.mul u u) = E₁.ring.zero 4) ∧
        (GradedRingIso A₀ A₁ → False) := by
  intro p hp
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
  have hpp : 0 < p * p := Nat.mul_pos hp0 hp0
  have hpp2 : 2 ≤ p * p := Nat.le_trans hp (Nat.le_mul_of_pos_right p hp0)
  have hplt : p < p * p := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hp0)
    (by rw [← Nat.two_mul]; exact Nat.mul_le_mul_right p hp)
  let c₀ : Fin (p * p) := fZero (p * p) hpp
  let c₁ : Fin (p * p) := ⟨p, hplt⟩
  let A₀ := mkEvenRing (p * p) hpp2 c₀
  let A₁ := mkEvenRing (p * p) hpp2 c₁
  let E₁ := mkBssPage1 p hp
  let E₂ := mkBssPage2 p hp
  let ρ₀ : GradedRingHom A₀ E₁.ring := mkModPHom p hp c₀ (Nat.zero_mod p)
  let ρ₁ : GradedRingHom A₁ E₁.ring := mkModPHom p hp c₁ (Nat.mod_self p)
  refine ⟨A₀, A₁, E₁, E₂, ρ₀, ρ₁,
    fun n => Equiv.refl _, fun n => Equiv.refl _, fun n => Equiv.refl _,
    rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    mkEvenRing_exponent (p * p) hpp2 c₀, mkEvenRing_not_exp_p p hp c₀,
    mkEvenRing_exponent (p * p) hpp2 c₁, mkEvenRing_not_exp_p p hp c₁,
    rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
    ⟨fun _ => Equiv.refl _, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩,
    mkBssPage2_exact p hp,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    ?_, ?_, ?_⟩
  · intro x
    change fMul (fZero (p * p) hpp) (fMul x x) = fZero (p * p) hpp
    exact fZero_mul hpp _
  · refine ⟨fOne (p * p) hpp2, ?_, ?_⟩
    · intro h
      have hv := congrArg Fin.val h
      change (p * ((1 * 1) % (p * p))) % (p * p) = 0 at hv
      have h1lt : 1 < p * p := Nat.lt_of_lt_of_le (by decide) hpp2
      rw [Nat.mul_one, Nat.mod_eq_of_lt h1lt, Nat.mul_one, Nat.mod_eq_of_lt hplt] at hv
      omega
    · apply Fin.ext
      change ((p * ((1 * 1) % (p * p))) % (p * p)) % p = 0
      rw [mod_p_of_mod_pp, Nat.mul_mod_right]
  · intro Φ
    let u : A₁.Comp 2 := fOne (p * p) hpp2
    let x : A₀.Comp 2 := (Φ.toEquiv 2).symm u
    have hx0 : A₀.mul x x = A₀.zero 4 := fZero_mul hpp _
    have hmul : A₁.mul u u = A₁.zero 4 := by
      have hu : Φ.toEquiv 2 x = u := (Φ.toEquiv 2).apply_symm_apply u
      rw [← hu, ← Φ.map_mul, hx0, Φ.map_zero]
    have hv := congrArg Fin.val hmul
    change (p * ((1 * 1) % (p * p))) % (p * p) = 0 at hv
    have h1lt : 1 < p * p := Nat.lt_of_lt_of_le (by decide) hpp2
    rw [Nat.mul_one, Nat.mod_eq_of_lt h1lt, Nat.mul_one, Nat.mod_eq_of_lt hplt] at hv
    omega

private lemma part2_exponent_p :
    ∀ (p : Nat) (hp : 2 ≤ p) (c : Fin p),
      let hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
      ∃ (B : GradedCommRing),
        IsEvenRingModel p hp0 c B ∧
        HasPosExponent p B ∧
        (c ≠ fZero p hp0 → ∃ u : B.Comp 2, B.mul u u ≠ B.zero 4) ∧
        (c = fZero p hp0 → ∀ u : B.Comp 2, B.mul u u = B.zero 4) := by
  intro p hp c
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
  refine ⟨mkEvenRing p hp c,
    ⟨fun _ => Equiv.refl _, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    mkEvenRing_exponent p hp c, ?_, ?_⟩
  · intro hc
    refine ⟨fOne p hp, ?_⟩
    change fMul c (fMul (fOne p hp) (fOne p hp)) ≠ fZero p hp0
    rw [fOne_mul hp, fMul_one hp]
    exact hc
  · intro hc u
    change fMul c (fMul u u) = fZero p hp0
    rw [hc, fZero_mul hp0]

private lemma part3_concrete_p2 :
    ∃ (A₁ Bexp : GradedCommRing) (E₁ : BocksteinPage) (ρ₁ : GradedRingHom A₁ E₁.ring),
      IsEvenRingModel 4 (by decide) ⟨2, by decide⟩ A₁ ∧
      IsEvenRingModel 2 (by decide) ⟨1, by decide⟩ Bexp ∧
      HasPosExponent 2 Bexp ∧
      ¬ HasPosExponent 2 A₁ ∧
      (∃ u : A₁.Comp 2, A₁.mul u u ≠ A₁.zero 4 ∧ ρ₁.toFun 4 (A₁.mul u u) = E₁.ring.zero 4) ∧
      (∃ u : Bexp.Comp 2, Bexp.mul u u ≠ Bexp.zero 4) := by
  let A₁ := mkEvenRing 4 (by decide) ⟨2, by decide⟩
  let Bexp := mkEvenRing 2 (by decide) ⟨1, by decide⟩
  let E₁ := mkBssPage1 2 (by decide)
  let ρ₁ : GradedRingHom A₁ E₁.ring := mkModPHom 2 (by decide) ⟨2, by decide⟩ rfl
  refine ⟨A₁, Bexp, E₁, ρ₁,
    ⟨fun _ => Equiv.refl _, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ => Equiv.refl _, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    mkEvenRing_exponent 2 (by decide) ⟨1, by decide⟩,
    mkEvenRing_not_exp_p 2 (by decide) ⟨2, by decide⟩,
    ⟨⟨1, by decide⟩, fun h => absurd (congrArg Fin.val h) (by decide), Fin.ext (by decide)⟩,
    ⟨⟨1, by decide⟩, fun h => absurd (congrArg Fin.val h) (by decide)⟩⟩

private theorem main_proved : type_of% @OMA.S_mo_106386.main :=
  ⟨part1_counterexample, part2_exponent_p, part3_concrete_p2⟩

end OMA.P_mo_106386

theorem OMA.solution : type_of% @OMA.S_mo_106386.main :=
  OMA.P_mo_106386.main_proved
