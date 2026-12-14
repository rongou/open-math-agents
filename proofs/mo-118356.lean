import OMAStatements.S_mo_118356
import Mathlib

-- Problem: mo-118356
-- Upstream: https://mathoverflow.net/questions/118356
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_118356
open OMA.S_mo_118356

def res (n : Int) : Fin 5 := ⟨(n % 5).toNat, by omega⟩

theorem res_val (n : Int) : (res n).val = (n % 5).toNat := rfl

theorem res_cast (n : Int) : ((res n).val : Int) = n % 5 := by
  simp [res, Int.toNat_of_nonneg (Int.emod_nonneg n (by decide : (5 : Int) ≠ 0))]

theorem pow_res (c : Nat) (n : Int) : pow11 c n = pow11 c ((res n).val : Int) := by
  unfold pow11
  rw [res_cast, Int.emod_emod]

theorem res_sum (n m : Int) :
    res (n + m) = ⟨((res n).val + (res m).val) % 5, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  change (res (n + m)).val = ((res n).val + (res m).val) % 5
  have h := res_cast (n + m)
  rw [Int.add_emod] at h
  have h₁ := res_cast n
  have h₂ := res_cast m
  omega

theorem res_neg (n : Int) :
    res (-n) = ⟨(5 - (res n).val) % 5, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  change (res (-n)).val = (5 - (res n).val) % 5
  have h := res_cast (-n)
  have h₁ := res_cast n
  have h₂ := (res n).isLt
  omega

theorem h_assoc (x y z : Fin 11 × Fin 5) :
    h55Mul (h55Mul x y) z = h55Mul x (h55Mul y z) := by
  rcases x with ⟨a, n⟩
  rcases y with ⟨b, m⟩
  rcases z with ⟨d, k⟩
  apply Prod.ext
  · apply Fin.ext
    change ((a.val + pow11 4 (n.val : Int) * b.val) % 11 +
        pow11 4 (((n.val + m.val) % 5 : Nat) : Int) * d.val) % 11 =
      (a.val + pow11 4 (n.val : Int) * ((b.val + pow11 4 (m.val : Int) * d.val) % 11)) % 11
    fin_cases n <;> fin_cases m <;> norm_num [pow11, Int.toNat] <;> omega
  · apply Fin.ext
    change ((n.val + m.val) % 5 + k.val) % 5 = (n.val + (m.val + k.val) % 5) % 5
    omega

theorem h_one_mul : ∀ x : Fin 11 × Fin 5, h55Mul (0, 0) x = x := by decide

theorem h_mul_one : ∀ x : Fin 11 × Fin 5, h55Mul x (0, 0) = x := by decide

theorem h_inv_mul : ∀ x : Fin 11 × Fin 5, h55Mul (h55Inv x) x = (0, 0) := by decide

theorem h_mul_inv : ∀ x : Fin 11 × Fin 5, h55Mul x (h55Inv x) = (0, 0) := by decide

def hGrp : Grp where
  Carrier := Fin 11 × Fin 5
  one := (0, 0)
  mul := h55Mul
  inv := h55Inv
  mul_assoc := h_assoc
  one_mul := h_one_mul
  mul_one := h_mul_one
  inv_mul := h_inv_mul
  mul_inv := h_mul_inv


theorem pow4 (n : Int) : pow11 4 n = pow11 4 (1 * n) := by simp

theorem pow5 (n : Int) : pow11 5 n = pow11 4 (2 * n) := by
  rw [pow_res 5 n, pow_res 4 (2 * n)]
  have h : res (2 * n) = res (2 * ((res n).val : Int)) := by
    apply Fin.ext
    have h₁ := res_cast (2 * n)
    have h₂ := res_cast (2 * ((res n).val : Int))
    have h₃ := res_cast n
    omega
  rw [h]
  generalize res n = r
  fin_cases r <;> decide

def red (d : Int) (x : Fin 11 × Int) : Fin 11 × Fin 5 :=
  (x.1, res (d * x.2))

theorem red_zero (d : Int) : red d (0, 0) = (0, 0) := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    simp [red, res]

theorem red_mul {c : Nat} {d : Int} (h : ∀ n, pow11 c n = pow11 4 (d * n))
    (x y : Fin 11 × Int) :
    red d (semiMul c x y) = h55Mul (red d x) (red d y) := by
  apply Prod.ext
  · apply Fin.ext
    change (x.1.val + pow11 c x.2 * y.1.val) % 11 =
      (x.1.val + pow11 4 ((res (d * x.2)).val : Int) * y.1.val) % 11
    rw [h x.2, ← pow_res]
  · change res (d * (x.2 + y.2)) =
      ⟨((res (d * x.2)).val + (res (d * y.2)).val) % 5, _⟩
    rw [mul_add, res_sum]

theorem red_inv {c : Nat} {d : Int} (h : ∀ n, pow11 c n = pow11 4 (d * n))
    (x : Fin 11 × Int) :
    red d (semiInv c x) = h55Inv (red d x) := by
  apply Prod.ext
  · apply Fin.ext
    change (pow11 c (-x.2) * (11 - x.1.val)) % 11 =
      (pow11 4 (-((res (d * x.2)).val : Int)) * (11 - x.1.val)) % 11
    have he : res (d * -x.2) = res (-((res (d * x.2)).val : Int)) := by
      have hred : res (((res (d * x.2)).val : Int)) = res (d * x.2) := by
        apply Fin.ext
        have h₂ := res_cast (((res (d * x.2)).val : Int))
        have h₃ := (res (d * x.2)).isLt
        omega
      rw [mul_neg, res_neg, res_neg, hred]
    rw [h, pow_res 4 (d * -x.2), he, ← pow_res]
  · change res (d * -x.2) = ⟨(5 - (res (d * x.2)).val) % 5, _⟩
    rw [mul_neg, res_neg]

theorem eq_of_red {d : Int} {x y : Fin 11 × Int} (h : red d x = red d y)
    (h₂ : x.2 = y.2) : x = y := Prod.ext (congrArg (fun p : Fin 11 × Fin 5 => p.1) h) h₂

def gamma (c : Nat) (d : Int) (h : ∀ n, pow11 c n = pow11 4 (d * n)) : Grp where
  Carrier := Fin 11 × Int
  one := (0, 0)
  mul := semiMul c
  inv := semiInv c
  mul_assoc := by
    intro x y z
    apply eq_of_red (d := d)
    · simp only [red_mul h, h_assoc]
    · change (x.2 + y.2) + z.2 = x.2 + (y.2 + z.2)
      omega
  one_mul := by
    intro x
    apply eq_of_red (d := d)
    · simp only [red_mul h, red_zero, h_one_mul]
    · change 0 + x.2 = x.2
      omega
  mul_one := by
    intro x
    apply eq_of_red (d := d)
    · simp only [red_mul h, red_zero, h_mul_one]
    · change x.2 + 0 = x.2
      omega
  inv_mul := by
    intro x
    apply eq_of_red (d := d)
    · simp only [red_mul h, red_inv h, red_zero, h_inv_mul]
    · change -x.2 + x.2 = 0
      omega
  mul_inv := by
    intro x
    apply eq_of_red (d := d)
    · simp only [red_mul h, red_inv h, red_zero, h_mul_inv]
    · change x.2 + -x.2 = 0
      omega

abbrev gamma4 : Grp := gamma 4 1 pow4
abbrev gamma5 : Grp := gamma 5 2 pow5

def proj {c : Nat} {d : Int} (h : ∀ n, pow11 c n = pow11 4 (d * n)) :
    GrpHom (gamma c d h) hGrp where
  toFun := red d
  map_one := red_zero d
  map_mul := red_mul h

theorem res_small (n : Fin 5) : res (n.val : Int) = n := by
  apply Fin.ext
  have h := res_cast (n.val : Int)
  have hn := n.isLt
  omega

theorem res_surj (d : Int) (hd : d = 1 ∨ d = 2) (n : Fin 5) :
    ∃ m : Int, res (d * m) = n := by
  rcases hd with rfl | rfl
  · exact ⟨n.val, by rw [one_mul, res_small]⟩
  · refine ⟨3 * (n.val : Int), ?_⟩
    apply Fin.ext
    have h := res_cast (2 * (3 * (n.val : Int)))
    have hn := n.isLt
    omega

theorem res_zero_iff (d : Int) (hd : d = 1 ∨ d = 2) (n : Int) :
    res (d * n) = 0 ↔ ∃ k : Int, 5 * k = n := by
  have h : res (d * n) = 0 ↔ (res (d * n)).val = 0 := by
    constructor
    · intro h
      rw [h]
      rfl
    · intro h
      apply Fin.ext
      exact h
  rw [h]
  have hr := res_cast (d * n)
  rcases hd with rfl | rfl <;> constructor
  all_goals
    first
    | intro hz
      refine ⟨n / 5, ?_⟩
      omega
    | rintro ⟨k, rfl⟩
      omega

theorem pow_z (c : Nat) (k : Int) : pow11 c (5 * k) = 1 := by
  unfold pow11
  rw [show (5 * k) % 5 = 0 by omega]
  rfl

theorem central {c : Nat} {d : Int} (h : ∀ n, pow11 c n = pow11 4 (d * n))
    (hd : d = 1 ∨ d = 2) :
    IsCentralZExt (gamma c d h) hGrp (fun k => (0, 5 * k)) (proj h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k l
    change ((0 : Fin 11), 5 * (k + l)) = semiMul c (0, 5 * k) (0, 5 * l)
    apply Prod.ext
    · apply Fin.ext
      simp [semiMul]
    · change 5 * (k + l) = 5 * k + 5 * l
      omega
  · intro k l eq
    have he : 5 * k = 5 * l := congrArg Prod.snd eq
    omega
  · intro k e
    change semiMul c (0, 5 * k) e = semiMul c e (0, 5 * k)
    apply Prod.ext
    · apply Fin.ext
      simp [semiMul, pow_z, Nat.mod_eq_of_lt e.1.isLt]
    · change 5 * k + e.2 = e.2 + 5 * k
      omega
  · rintro ⟨a,n⟩
    obtain ⟨m, hm⟩ := res_surj d hd n
    exact ⟨(a,m), Prod.ext rfl hm⟩
  · rintro ⟨a,n⟩
    change (a, res (d * n)) = ((0 : Fin 11), (0 : Fin 5)) ↔
      ∃ k : Int, ((0 : Fin 11), 5 * k) = (a,n)
    constructor
    · intro eq
      have ha : a = 0 := congrArg Prod.fst eq
      have hn : res (d * n) = 0 := congrArg Prod.snd eq
      obtain ⟨k,hk⟩ := (res_zero_iff d hd n).mp hn
      exact ⟨k, Prod.ext ha.symm hk⟩
    · rintro ⟨k,hk⟩
      have ha : 0 = a := congrArg Prod.fst hk
      have hn : 5 * k = n := congrArg Prod.snd hk
      exact Prod.ext ha.symm ((res_zero_iff d hd n).mpr ⟨k,hn⟩)


theorem semi_zero_exp (c : Nat) (a b : Fin 11) :
    semiMul c (a, 0) (b, 0) = (a + b, 0) := by
  apply Prod.ext
  · apply Fin.ext
    change (a.val + pow11 c 0 * b.val) % 11 = (a + b).val
    rw [show pow11 c 0 = 1 by rfl, one_mul, Fin.val_add]
  · rfl

theorem semi_zero_first (c : Nat) (n m : Int) :
    semiMul c (0, n) (0, m) = (0, n + m) := by
  apply Prod.ext
  · apply Fin.ext
    simp [semiMul]
  · rfl

theorem semi_split (c : Nat) (x : Fin 11 × Int) :
    semiMul c (x.1, 0) (0, x.2) = x := by
  apply Prod.ext
  · apply Fin.ext
    simp [semiMul, Nat.mod_eq_of_lt x.1.isLt]
  · change 0 + x.2 = x.2
    omega

def torsionSecond (f : GrpHom gamma4 gamma5) : Fin 11 →+ Int where
  toFun a := (f.toFun (a, 0)).2
  map_zero' := congrArg (fun p : Fin 11 × Int => p.2) f.map_one
  map_add' := by
    intro a b
    have hm := f.map_mul (a, 0) (b, 0)
    change f.toFun (semiMul 4 (a, 0) (b, 0)) =
      semiMul 5 (f.toFun (a, 0)) (f.toFun (b, 0)) at hm
    rw [semi_zero_exp] at hm
    exact congrArg (fun p : Fin 11 × Int => p.2) hm

theorem torsion_zero (f : GrpHom gamma4 gamma5) (a : Fin 11) :
    (f.toFun (a, 0)).2 = 0 := by
  have h := map_nsmul (torsionSecond f) 11 a
  have ha : 11 • a = 0 := (by decide : ∀ a : Fin 11, 11 • a = 0) a
  rw [ha, map_zero, nsmul_eq_mul] at h
  change 0 = 11 * (f.toFun (a, 0)).2 at h
  omega

def zSecond (f : GrpHom gamma4 gamma5) : Int →+ Int where
  toFun n := (f.toFun (0, n)).2
  map_zero' := congrArg (fun p : Fin 11 × Int => p.2) f.map_one
  map_add' := by
    intro n m
    have hm := f.map_mul (0, n) (0, m)
    change f.toFun (semiMul 4 (0, n) (0, m)) =
      semiMul 5 (f.toFun (0, n)) (f.toFun (0, m)) at hm
    rw [semi_zero_first] at hm
    exact congrArg (fun p : Fin 11 × Int => p.2) hm

theorem second_formula (f : GrpHom gamma4 gamma5) (x : Fin 11 × Int) :
    (f.toFun x).2 = x.2 * (f.toFun (0, 1)).2 := by
  have hm := f.map_mul (x.1, 0) (0, x.2)
  change f.toFun (semiMul 4 (x.1, 0) (0, x.2)) =
    semiMul 5 (f.toFun (x.1, 0)) (f.toFun (0, x.2)) at hm
  rw [semi_split] at hm
  have h := congrArg (fun p : Fin 11 × Int => p.2) hm
  change (f.toFun x).2 = (f.toFun (x.1, 0)).2 + (f.toFun (0, x.2)).2 at h
  rw [torsion_zero, zero_add] at h
  have hz := map_zsmul (zSecond f) x.2 (1 : Int)
  simp only [zsmul_eq_mul, mul_one] at hz
  change (f.toFun (0, x.2)).2 = x.2 * (f.toFun (0, 1)).2 at hz
  exact h.trans hz

def torsionFirst (f : GrpHom gamma4 gamma5) : Fin 11 →+ Fin 11 where
  toFun a := (f.toFun (a, 0)).1
  map_zero' := congrArg (fun p : Fin 11 × Int => p.1) f.map_one
  map_add' := by
    intro a b
    have hm := f.map_mul (a, 0) (b, 0)
    change f.toFun (semiMul 4 (a, 0) (b, 0)) =
      semiMul 5 (f.toFun (a, 0)) (f.toFun (b, 0)) at hm
    rw [semi_zero_exp] at hm
    have ha : f.toFun (a, 0) = ((f.toFun (a, 0)).1, 0) :=
      Prod.ext rfl (torsion_zero f a)
    have hb : f.toFun (b, 0) = ((f.toFun (b, 0)).1, 0) :=
      Prod.ext rfl (torsion_zero f b)
    conv at hm => rhs; rw [ha, hb, semi_zero_exp]
    exact congrArg (fun p : Fin 11 × Int => p.1) hm

theorem noniso : IsEmpty (GrpIso gamma4 gamma5) := by
  refine ⟨?_⟩
  intro iso
  let f := iso.toHom
  have hf : Function.Injective f.toFun := fun _ _ h => by
    have he := congrArg iso.invHom.toFun h
    exact (iso.left_inv _).symm.trans (he.trans (iso.left_inv _))
  let k := (f.toFun (0, 1)).2
  have hk : k = 1 ∨ k = -1 := by
    let x := iso.invHom.toFun (0, 1)
    have h := second_formula f x
    have he : f.toFun x = (0, 1) := iso.right_inv (0, 1)
    rw [he] at h
    exact Int.eq_one_or_neg_one_of_mul_eq_one (by
      rw [mul_comm]
      exact h.symm)
  let a := (f.toFun (1, 0)).1
  have ha : a ≠ 0 := by
    intro he
    have h : f.toFun (1, 0) = f.toFun (0, 0) := by
      have hz : f.toFun (0, 0) = (0, 0) := f.map_one
      rw [hz]
      exact Prod.ext he (torsion_zero f 1)
    have hh := hf h
    have hh' : (1 : Fin 11) = 0 := congrArg (fun p : Fin 11 × Int => p.1) hh
    exact (by decide : (1 : Fin 11) ≠ 0) hh'
  have h4 : (f.toFun (4, 0)).1 = 4 * a := by
    have h := map_nsmul (torsionFirst f) 4 (1 : Fin 11)
    rw [show 4 • (1 : Fin 11) = 4 by decide] at h
    have he : ∀ z : Fin 11, 4 • z = 4 * z := by decide
    exact h.trans (he _)
  have hrel : semiMul 4 (0, 1) (1, 0) = semiMul 4 (4, 0) (0, 1) := by decide
  have h₁ := f.map_mul (0, 1) (1, 0)
  have h₂ := f.map_mul (4, 0) (0, 1)
  change f.toFun (semiMul 4 (0, 1) (1, 0)) =
    semiMul 5 (f.toFun (0, 1)) (f.toFun (1, 0)) at h₁
  change f.toFun (semiMul 4 (4, 0) (0, 1)) =
    semiMul 5 (f.toFun (4, 0)) (f.toFun (0, 1)) at h₂
  rw [hrel] at h₁
  have hm := congrArg (fun p : Fin 11 × Int => p.1.val) (h₁.symm.trans h₂)
  change ((f.toFun (0, 1)).1.val + pow11 5 k * a.val) % 11 =
    ((f.toFun (4, 0)).1.val + pow11 5 (f.toFun (4, 0)).2 * (f.toFun (0, 1)).1.val) % 11 at hm
  rw [h4, torsion_zero, show pow11 5 0 = 1 by rfl, Fin.val_mul, one_mul] at hm
  change ((f.toFun (0, 1)).1.val + pow11 5 k * a.val) % 11 =
    ((4 * a.val) % 11 + (f.toFun (0, 1)).1.val) % 11 at hm
  have ha' : a.val ≠ 0 := by
    intro he
    exact ha (Fin.ext he)
  rcases hk with hk | hk
  · rw [hk, show pow11 5 1 = 5 by decide] at hm
    omega
  · rw [hk, show pow11 5 (-1) = 9 by decide] at hm
    have hab := a.isLt
    omega

end OMA.Aux_mo_118356

theorem OMA.solution : type_of% @OMA.S_mo_118356.main := by
  open OMA.S_mo_118356 OMA.Aux_mo_118356 in
  refine ⟨hGrp, gamma4, gamma5, ?_, ?_, ?_, ?_, ?_, ?_, noniso, ?_⟩
  · exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  · refine ⟨(0, 1), (1, 0), ?_⟩
    change h55Mul (0, 1) (1, 0) ≠ h55Mul (1, 0) (0, 1)
    decide
  · exact ⟨fun k => (0, 5 * k), proj pow4, central pow4 (Or.inl rfl)⟩
  · exact ⟨fun k => (0, 5 * k), proj pow5, central pow5 (Or.inr rfl)⟩
  · intro Space pi E he X Y hx hy hxy
    obtain ⟨i⟩ := he X Y hxy
    rw [hx, hy] at i
    exact noniso.false i
