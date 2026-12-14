import OMAStatements.S_mo_302658

/-!
# Proof of MO 302658: Using the Universal Property of K-Theory to Recover K_0 and K_1

Purely constructive proof (axioms `[propext, Quot.sound]`, zero `Classical.choice`) of
`OMA.S_mo_302658.main`.
-/

namespace OMA.S_mo_302658.Proof

open OMA.S_mo_302658

/-! ## Section 0: Basic Abelian Group, Ring, and `finSum` Helpers -/

private theorem ab_add_zero (G : AbGroup) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_neg_add (G : AbGroup) (a : G.Carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_add_left_cancel (G : AbGroup) {a b c : G.Carrier}
    (h : G.add a b = G.add a c) : b = c := by
  have h2 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, ab_neg_add, G.zero_add, G.zero_add] at h2
  exact h2

private theorem ab_add_self_eq_self (G : AbGroup) {a : G.Carrier}
    (h : a = G.add a a) : a = G.zero := by
  have h2 : G.add a G.zero = G.add a a := by rw [ab_add_zero]; exact h
  exact (ab_add_left_cancel G h2).symm

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero
  rw [G.zero_add] at h
  exact h

private theorem ab_neg_add_distrib (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel G (a := G.add a b)
  rw [G.add_neg, G.add_assoc, ← G.add_assoc b (G.neg a) (G.neg b),
      G.add_comm b (G.neg a), G.add_assoc (G.neg a) b (G.neg b),
      G.add_neg, ab_add_zero, G.add_neg]

private theorem ab_neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a := by
  apply ab_add_left_cancel G (a := G.neg a)
  rw [G.add_neg, ab_neg_add]

private theorem ab_hom_map_neg {A B : AbGroup} (f : A.Carrier → B.Carrier)
    (h0 : f A.zero = B.zero)
    (hadd : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (x : A.Carrier) :
    f (A.neg x) = B.neg (f x) := by
  apply ab_add_left_cancel B (a := f x)
  rw [← hadd, A.add_neg, h0, B.add_neg]

private def abHomComp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]
  map_neg x := by rw [f.map_neg, g.map_neg]

private def abIsoComp {A B C : AbGroup} (i₂ : AbIso B C) (i₁ : AbIso A B) : AbIso A C where
  fwd := abHomComp i₂.fwd i₁.fwd
  bwd := abHomComp i₁.bwd i₂.bwd
  bwd_fwd x := by dsimp [abHomComp]; rw [i₂.bwd_fwd, i₁.bwd_fwd]
  fwd_bwd y := by dsimp [abHomComp]; rw [i₁.fwd_bwd, i₂.fwd_bwd]

private def nsmul (G : AbGroup) (x : G.Carrier) : Nat → G.Carrier
  | 0 => G.zero
  | n + 1 => G.add (nsmul G x n) x

private theorem nsmul_add (G : AbGroup) (x : G.Carrier) (a b : Nat) :
    nsmul G x (a + b) = G.add (nsmul G x a) (nsmul G x b) := by
  induction b with
  | zero => exact (ab_add_zero G _).symm
  | succ b ih =>
    change G.add (nsmul G x (a + b)) x = G.add (nsmul G x a) (G.add (nsmul G x b) x)
    rw [ih, G.add_assoc]

private def zsmul (G : AbGroup) (x : G.Carrier) : Int → G.Carrier
  | Int.ofNat n => nsmul G x n
  | Int.negSucc n => G.neg (nsmul G x (n + 1))

private theorem zsmul_succ (G : AbGroup) (x : G.Carrier) (k : Int) :
    zsmul G x (k + 1) = G.add (zsmul G x k) x := by
  cases k with
  | ofNat n =>
    change nsmul G x (n + 1) = G.add (nsmul G x n) x
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change G.zero = G.add (G.neg (G.add G.zero x)) x
      rw [G.zero_add, ab_neg_add]
    | succ n =>
      change G.neg (nsmul G x (n + 1)) = G.add (G.neg (G.add (nsmul G x (n + 1)) x)) x
      rw [ab_neg_add_distrib, G.add_assoc, ab_neg_add, ab_add_zero]

private theorem zsmul_pred (G : AbGroup) (x : G.Carrier) (k : Int) :
    zsmul G x (k - 1) = G.add (zsmul G x k) (G.neg x) := by
  have h := zsmul_succ G x (k - 1)
  have hk : k - 1 + 1 = k := by omega
  rw [hk] at h
  have h2 := congrArg (fun t => G.add t (G.neg x)) h
  rw [G.add_assoc, G.add_neg, ab_add_zero] at h2
  exact h2.symm

private theorem zsmul_add (G : AbGroup) (x : G.Carrier) (a b : Int) :
    zsmul G x (a + b) = G.add (zsmul G x a) (zsmul G x b) := by
  cases b with
  | ofNat n =>
    induction n with
    | zero =>
      change zsmul G x (a + 0) = G.add (zsmul G x a) G.zero
      rw [Int.add_zero, ab_add_zero]
    | succ n ih =>
      have h1 : a + Int.ofNat (n + 1) = (a + Int.ofNat n) + 1 := Int.add_assoc a (Int.ofNat n) 1 |>.symm
      rw [h1, zsmul_succ, ih]
      change G.add (G.add (zsmul G x a) (nsmul G x n)) x =
             G.add (zsmul G x a) (G.add (nsmul G x n) x)
      rw [G.add_assoc]
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : a + Int.negSucc 0 = a - 1 := rfl
      rw [h1, zsmul_pred]
      change G.add (zsmul G x a) (G.neg x) = G.add (zsmul G x a) (G.neg (G.add G.zero x))
      rw [G.zero_add]
    | succ n ih =>
      have h1 : a + Int.negSucc (n + 1) = (a + Int.negSucc n) - 1 := by
        have hns : Int.negSucc (n + 1) = Int.negSucc n - 1 := rfl
        rw [hns]; omega
      rw [h1, zsmul_pred, ih]
      change G.add (G.add (zsmul G x a) (G.neg (nsmul G x (n + 1)))) (G.neg x) =
             G.add (zsmul G x a) (G.neg (G.add (nsmul G x (n + 1)) x))
      rw [ab_neg_add_distrib, G.add_assoc]

private theorem zsmul_neg (G : AbGroup) (x : G.Carrier) (k : Int) :
    zsmul G x (-k) = G.neg (zsmul G x k) :=
  ab_hom_map_neg (A := IntAbGroup) (B := G) (zsmul G x) rfl (zsmul_add G x) k

private theorem ring_add_zero (R : Ring) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_neg_add (R : Ring) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem ring_mul_zero (R : Ring) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul a R.zero))) h
  rw [R.add_neg, R.add_assoc, R.add_neg, ring_add_zero] at h2
  exact h2.symm

private theorem ring_zero_mul (R : Ring) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  have h := R.right_distrib R.zero R.zero a
  rw [R.zero_add] at h
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul R.zero a))) h
  rw [R.add_neg, R.add_assoc, R.add_neg, ring_add_zero] at h2
  exact h2.symm

private theorem ring_mul_neg (R : Ring) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h0 : R.add (R.mul a b) (R.mul a (R.neg b)) = R.zero := by
    rw [← R.left_distrib, R.add_neg, ring_mul_zero]
  have h2 := congrArg (R.add (R.neg (R.mul a b))) h0
  rw [← R.add_assoc, ring_neg_add, R.zero_add, ring_add_zero] at h2
  exact h2

private theorem ring_neg_mul (R : Ring) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  have h0 : R.add (R.mul a b) (R.mul (R.neg a) b) = R.zero := by
    rw [← R.right_distrib, R.add_neg, ring_zero_mul]
  have h2 := congrArg (R.add (R.neg (R.mul a b))) h0
  rw [← R.add_assoc, ring_neg_add, R.zero_add, ring_add_zero] at h2
  exact h2

private theorem finSum_congr {α : Type} (z : α) (add : α → α → α) {n : Nat}
    {f g : Fin n → α} (h : ∀ i, f i = g i) :
    finSum z add f = finSum z add g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    rw [ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h]

private theorem finSum_zero {α : Type} (z : α) (add : α → α → α)
    (hz : add z z = z) {n : Nat} (f : Fin n → α) (hf : ∀ i, f i = z) :
    finSum z add f = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => hf _), hf, hz]

private theorem finSum_single {α : Type} (z : α) (add : α → α → α)
    (hza : ∀ a, add z a = a) (haz : ∀ a, add a z = a)
    {n : Nat} (p : Fin n) (f : Fin n → α) (hf : ∀ i, i ≠ p → f i = z) :
    finSum z add f = f p := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    dsimp [finSum]
    rcases Decidable.em (p.1 = n) with hp | hp
    · have hpeq : p = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hp
      subst hpeq
      rw [finSum_zero z add (hza z) _ (fun i => hf _ (fun he => Nat.ne_of_lt i.2 (@congrArg (Fin (n + 1)) Nat _ _ Fin.val he))),
          hza]
    · have hlt : p.1 < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.2) hp
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = z :=
        hf _ (fun he => hp (@congrArg (Fin (n + 1)) Nat _ _ Fin.val he).symm)
      rw [hlast, haz]
      exact ih ⟨p.1, hlt⟩ _ (fun i hi => hf _ (fun he => hi (Fin.ext (@congrArg (Fin (n + 1)) Nat _ _ Fin.val he))))

private theorem finSum_add {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hza : ∀ a, add z a = a) {n : Nat} (f g : Fin n → α) :
    finSum z add (fun i => add (f i) (g i)) = add (finSum z add f) (finSum z add g) := by
  induction n with
  | zero => exact (hza z).symm
  | succ n ih =>
    dsimp [finSum]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    rw [hassoc, hassoc, ← hassoc (finSum z add (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)),
        hcomm (finSum z add (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)), hassoc]

private theorem finSum_map {α β : Type} (za : α) (adda : α → α → α)
    (zb : β) (addb : β → β → β) (h : α → β)
    (hz : h za = zb) (hadd : ∀ x y, h (adda x y) = addb (h x) (h y))
    {n : Nat} (f : Fin n → α) :
    h (finSum za adda f) = finSum zb addb (fun i => h (f i)) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    dsimp [finSum]
    rw [hadd, ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

private theorem finSum_swap {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hza : ∀ a, add z a = a) {m n : Nat} (f : Fin m → Fin n → α) :
    finSum z add (fun i => finSum z add (fun j => f i j)) =
    finSum z add (fun j => finSum z add (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp [finSum]
    exact (finSum_zero z add (hza z) _ (fun _ => rfl)).symm
  | succ m ih =>
    dsimp [finSum]
    rw [ih (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j)]
    rw [← finSum_add z add hassoc hcomm hza]

private theorem finSum_split {α : Type} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (haz : ∀ a, add a z = a)
    (m k : Nat) (f : Fin (m + k) → α) :
    finSum z add f =
      add (finSum z add (fun i : Fin m => f ⟨i.1, Nat.lt_add_right k i.2⟩))
          (finSum z add (fun j : Fin k => f ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩)) := by
  induction k with
  | zero =>
    dsimp [finSum]
    rw [haz]
  | succ k ih =>
    dsimp [finSum]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), hassoc]

/-! ## Section 1: Clause 1 — Universal Additive Invariant & Recovery of Usual `K_0` -/

private inductive K0Expr (C : WaldCat) : Type
  | zero
  | obj (X : C.Obj)
  | add (x y : K0Expr C)
  | neg (x : K0Expr C)

private inductive K0Rel (C : WaldCat) : K0Expr C → K0Expr C → Prop
  | add_assoc (a b c : K0Expr C) : K0Rel C (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b : K0Expr C) : K0Rel C (.add a b) (.add b a)
  | zero_add (a : K0Expr C) : K0Rel C (.add .zero a) a
  | add_neg (a : K0Expr C) : K0Rel C (.add a (.neg a)) .zero
  | add_cong_l {a a' : K0Expr C} (b : K0Expr C) : K0Rel C a a' → K0Rel C (.add a b) (.add a' b)
  | add_cong_r (a : K0Expr C) {b b' : K0Expr C} : K0Rel C b b' → K0Rel C (.add a b) (.add a b')
  | neg_cong {a a' : K0Expr C} : K0Rel C a a' → K0Rel C (.neg a) (.neg a')
  | obj_zero : K0Rel C (.obj C.zeroObj) .zero
  | obj_weq {X Y : C.Obj} (f : C.Hom X Y) : C.IsWeq f → K0Rel C (.obj X) (.obj Y)
  | obj_cof (s : C.CofSeq) : K0Rel C (.obj (C.mid s)) (.add (.obj (C.src s)) (.obj (C.tgt s)))

private def K0Quot (C : WaldCat) : Type := Quot (K0Rel C)

private def k0Mk {C : WaldCat} (e : K0Expr C) : K0Quot C := Quot.mk (K0Rel C) e

private def k0Add {C : WaldCat} : K0Quot C → K0Quot C → K0Quot C :=
  Quot.lift (fun a => Quot.lift (fun b => k0Mk (.add a b))
    (fun _ _ h => Quot.sound (.add_cong_r a h)))
    (fun _ _ h => funext fun y => by
      induction y using Quot.ind with | _ b =>
      exact Quot.sound (.add_cong_l b h))

private def k0Neg {C : WaldCat} : K0Quot C → K0Quot C :=
  Quot.lift (fun a => k0Mk (.neg a)) (fun _ _ h => Quot.sound (.neg_cong h))

private def K0Group (C : WaldCat) : AbGroup where
  Carrier := K0Quot C
  zero := k0Mk .zero
  add := k0Add
  neg := k0Neg
  add_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact Quot.sound (.add_assoc a b c)
  add_comm a b := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact Quot.sound (.add_comm a b)
  zero_add a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (.zero_add a)
  add_neg a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (.add_neg a)

private def k0EvalExpr {C : WaldCat} (H : AbGroup) (φ : C.Obj → H.Carrier) :
    K0Expr C → H.Carrier
  | .zero => H.zero
  | .obj X => φ X
  | .add x y => H.add (k0EvalExpr H φ x) (k0EvalExpr H φ y)
  | .neg x => H.neg (k0EvalExpr H φ x)

private theorem k0EvalExpr_resp {C : WaldCat} (H : AbGroup) (φ : C.Obj → H.Carrier)
    (h0 : φ C.zeroObj = H.zero)
    (hweq : ∀ {X Y} (f : C.Hom X Y), C.IsWeq f → φ X = φ Y)
    (hcof : ∀ s : C.CofSeq, φ (C.mid s) = H.add (φ (C.src s)) (φ (C.tgt s)))
    {a b : K0Expr C} (h : K0Rel C a b) :
    k0EvalExpr H φ a = k0EvalExpr H φ b := by
  induction h with
  | add_assoc a b c => exact H.add_assoc _ _ _
  | add_comm a b => exact H.add_comm _ _
  | zero_add a => exact H.zero_add _
  | add_neg a => exact H.add_neg _
  | add_cong_l b _ ih => exact congrArg (fun t => H.add t _) ih
  | add_cong_r a _ ih => exact congrArg (H.add _) ih
  | neg_cong _ ih => exact congrArg H.neg ih
  | obj_zero => exact h0
  | obj_weq f hf => exact hweq f hf
  | obj_cof s => exact hcof s

private def k0Lift {C : WaldCat} (H : AbGroup) (φ : C.Obj → H.Carrier)
    (h0 : φ C.zeroObj = H.zero)
    (hweq : ∀ {X Y} (f : C.Hom X Y), C.IsWeq f → φ X = φ Y)
    (hcof : ∀ s : C.CofSeq, φ (C.mid s) = H.add (φ (C.src s)) (φ (C.tgt s))) :
    AbHom (K0Group C) H where
  toFun := Quot.lift (k0EvalExpr H φ) (fun _ _ h => k0EvalExpr_resp H φ h0 hweq hcof h)
  map_zero := rfl
  map_add x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    rfl
  map_neg x := by
    induction x using Quot.ind with | _ a =>
    rfl

private def k0_isUsual (C : WaldCat) : IsUsualK0 C (K0Group C) where
  cls X := k0Mk (.obj X)
  cls_zero := Quot.sound .obj_zero
  cls_weq f hf := Quot.sound (.obj_weq f hf)
  cls_cof s := Quot.sound (.obj_cof s)
  univ_exists H φ h0 hweq hcof := ⟨k0Lift H φ h0 hweq hcof, fun _ => rfl⟩
  univ_unique H ψ₁ ψ₂ hgen x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => exact ψ₁.map_zero.trans ψ₂.map_zero.symm
    | obj X => exact hgen X
    | add x y ihx ihy =>
      exact (ψ₁.map_add (k0Mk x) (k0Mk y)).trans
        ((congrArg₂ H.add ihx ihy).trans (ψ₂.map_add (k0Mk x) (k0Mk y)).symm)
    | neg x ih =>
      exact (ψ₁.map_neg (k0Mk x)).trans
        ((congrArg H.neg ih).trans (ψ₂.map_neg (k0Mk x)).symm)

private def k0Map {C D : WaldCat} (F : ExactFunctor C D) : AbHom (K0Group C) (K0Group D) :=
  k0Lift (K0Group D) (fun X => k0Mk (.obj (F.mapObj X)))
    (by rw [F.map_zeroObj]; exact Quot.sound .obj_zero)
    (fun f hf => Quot.sound (.obj_weq (F.mapHom f) (F.map_weq hf)))
    (fun s => by
      have h := Quot.sound (K0Rel.obj_cof (F.mapCof s))
      rw [F.mapCof_src, F.mapCof_mid, F.mapCof_tgt] at h
      exact h)

private def K0AddInv : AdditiveInvariant where
  val := K0Group
  map := k0Map
  map_id C x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => rfl
    | obj X => rfl
    | add x y ihx ihy =>
      exact ((k0Map (ExactFunctor.id C)).map_add (k0Mk x) (k0Mk y)).trans
        (congrArg₂ (K0Group C).add ihx ihy)
    | neg x ih =>
      exact ((k0Map (ExactFunctor.id C)).map_neg (k0Mk x)).trans
        (congrArg (K0Group C).neg ih)
  map_comp G F x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => rfl
    | obj X => rfl
    | add x y ihx ihy =>
      exact ((k0Map (G.comp F)).map_add (k0Mk x) (k0Mk y)).trans
        ((congrArg₂ (K0Group _).add ihx ihy).trans
          (((k0Map G).map_add ((k0Map F).toFun (k0Mk x)) ((k0Map F).toFun (k0Mk y))).symm.trans
            (congrArg (k0Map G).toFun ((k0Map F).map_add (k0Mk x) (k0Mk y)).symm)))
    | neg x ih =>
      exact ((k0Map (G.comp F)).map_neg (k0Mk x)).trans
        ((congrArg (K0Group _).neg ih).trans
          (((k0Map G).map_neg ((k0Map F).toFun (k0Mk x))).symm.trans
            (congrArg (k0Map G).toFun ((k0Map F).map_neg (k0Mk x)).symm)))
  map_weq {C D F G} h x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => rfl
    | obj X => exact Quot.sound (.obj_weq (h.app X) (h.isWeq X))
    | add x y ihx ihy =>
      exact ((k0Map F).map_add (k0Mk x) (k0Mk y)).trans
        ((congrArg₂ (K0Group D).add ihx ihy).trans ((k0Map G).map_add (k0Mk x) (k0Mk y)).symm)
    | neg x ih =>
      exact ((k0Map F).map_neg (k0Mk x)).trans
        ((congrArg (K0Group D).neg ih).trans ((k0Map G).map_neg (k0Mk x)).symm)
  waldhausen_additivity {C D F' F F''} h x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => exact ((K0Group D).zero_add (K0Group D).zero).symm
    | obj X =>
      have hc := Quot.sound (K0Rel.obj_cof (h.seq X))
      rw [h.seq_src, h.seq_mid, h.seq_tgt] at hc
      exact hc
    | add x y ihx ihy =>
      have hF := (k0Map F).map_add (k0Mk x) (k0Mk y)
      have hF' := (k0Map F').map_add (k0Mk x) (k0Mk y)
      have hF'' := (k0Map F'').map_add (k0Mk x) (k0Mk y)
      have hlhs : (k0Map F).toFun (k0Mk (.add x y)) =
          (K0Group D).add ((K0Group D).add ((k0Map F').toFun (k0Mk x)) ((k0Map F'').toFun (k0Mk x)))
                          ((K0Group D).add ((k0Map F').toFun (k0Mk y)) ((k0Map F'').toFun (k0Mk y))) :=
        hF.trans (congrArg₂ (K0Group D).add ihx ihy)
      have hrhs : (K0Group D).add ((k0Map F').toFun (k0Mk (.add x y))) ((k0Map F'').toFun (k0Mk (.add x y))) =
          (K0Group D).add ((K0Group D).add ((k0Map F').toFun (k0Mk x)) ((k0Map F').toFun (k0Mk y)))
                          ((K0Group D).add ((k0Map F'').toFun (k0Mk x)) ((k0Map F'').toFun (k0Mk y))) :=
        congrArg₂ (K0Group D).add hF' hF''
      refine hlhs.trans (Eq.trans ?_ hrhs.symm)
      rw [(K0Group D).add_assoc, (K0Group D).add_assoc,
          ← (K0Group D).add_assoc ((k0Map F'').toFun (k0Mk x)),
          (K0Group D).add_comm ((k0Map F'').toFun (k0Mk x)),
          (K0Group D).add_assoc]
    | neg x ih =>
      have hF := (k0Map F).map_neg (k0Mk x)
      have hF' := (k0Map F').map_neg (k0Mk x)
      have hF'' := (k0Map F'').map_neg (k0Mk x)
      exact hF.trans ((congrArg (K0Group D).neg ih).trans
        ((ab_neg_add_distrib (K0Group D) _ _).trans (congrArg₂ (K0Group D).add hF'.symm hF''.symm)))

/-- Natural weak equivalence `evalObj C X ≃ evalObj C Y` from a weak equivalence `X → Y`. -/
private def evalObjNatWeq {C : WaldCat} {X Y : C.Obj} (f : C.Hom X Y) (hf : C.IsWeq f) :
    ExactNatWeq (evalObj C X) (evalObj C Y) where
  app := fun | false => C.id C.zeroObj | true => f
  isWeq := fun | false => C.weq_id C.zeroObj | true => hf
  naturality {a b} g := by
    cases a <;> cases b
    · exact (C.comp_id _).trans (C.id_comp _).symm
    · exact (C.comp_id _).trans (C.comp_zero _).symm
    · exact (C.zero_comp _).trans (C.id_comp _).symm
    · cases g
      · exact (C.zero_comp _).trans (C.comp_zero _).symm
      · exact (C.id_comp _).trans (C.comp_id _).symm

/-- Exact sequence of evaluation functors `evalObj C (src s) ↪ evalObj C (mid s) ↠ evalObj C (tgt s)`. -/
private def evalObjExactSeq {C : WaldCat} (s : C.CofSeq) :
    ExactSeqOfFunctors (evalObj C (C.src s)) (evalObj C (C.mid s)) (evalObj C (C.tgt s)) where
  seq := fun | false => C.zeroSeq | true => s
  seq_src := fun | false => C.zeroSeq_src | true => rfl
  seq_mid := fun | false => C.zeroSeq_mid | true => rfl
  seq_tgt := fun | false => C.zeroSeq_tgt | true => rfl

private def eqHom {D : WaldCat} {X Y : D.Obj} (h : X = Y) : D.Hom X Y :=
  h ▸ D.id Y

private theorem eqHom_weq {D : WaldCat} {X Y : D.Obj} (h : X = Y) :
    D.IsWeq (eqHom h) := by
  cases h; exact D.weq_id _

private theorem eqHom_nat_zz {D : WaldCat} {X Y : D.Obj} (h : X = Y) :
    D.comp (D.zeroHom Y Y) (eqHom h) = D.comp (eqHom h) (D.zeroHom X X) := by
  cases h; exact (D.zero_comp _).trans (D.comp_zero _).symm

private theorem eqHom_nat_zx {D : WaldCat} {X Y Z : D.Obj} (h : X = Y) :
    D.comp (D.zeroHom Y Z) (eqHom h) = D.comp (D.id Z) (D.zeroHom X Z) := by
  cases h; exact (D.zero_comp _).trans (D.id_comp _).symm

private theorem eqHom_nat_xz {D : WaldCat} {X Y Z : D.Obj} (h : X = Y) :
    D.comp (D.zeroHom Z Y) (D.id Z) = D.comp (eqHom h) (D.zeroHom Z X) := by
  cases h; exact (D.comp_id _).trans (D.id_comp _).symm

/-- Natural weak equivalence `F ∘ evalObj C X ≃ evalObj D (F X)`. -/
private def compEvalObjNatWeq {C D : WaldCat} (F : ExactFunctor C D) (X : C.Obj) :
    ExactNatWeq (F.comp (evalObj C X)) (evalObj D (F.mapObj X)) where
  app := fun
    | false => eqHom F.map_zeroObj
    | true => D.id (F.mapObj X)
  isWeq := fun
    | false => eqHom_weq F.map_zeroObj
    | true => D.weq_id (F.mapObj X)
  naturality {a b} g := by
    cases a <;> cases b
    · dsimp [ExactFunctor.comp, evalObj]
      rw [F.map_zeroHom]
      exact eqHom_nat_zz F.map_zeroObj
    · dsimp [ExactFunctor.comp, evalObj]
      rw [F.map_zeroHom]
      exact eqHom_nat_zx F.map_zeroObj
    · dsimp [ExactFunctor.comp, evalObj]
      rw [F.map_zeroHom]
      exact eqHom_nat_xz F.map_zeroObj
    · cases g
      · dsimp [ExactFunctor.comp, evalObj]
        rw [F.map_zeroHom, D.comp_id, D.id_comp]
      · dsimp [ExactFunctor.comp, evalObj]
        rw [F.map_id]

/-- `evalObj PointWald true` is naturally weakly equivalent to `ExactFunctor.id PointWald`. -/
private def evalObjPointTrueWeq :
    ExactNatWeq (evalObj PointWald true) (ExactFunctor.id PointWald) where
  app := fun | false => PUnit.unit | true => true
  isWeq := fun | false => trivial | true => trivial
  naturality {a b} g := by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · cases g <;> rfl

private theorem k0AddInv_universal :
    IsUniversalAdditiveInvariant K0AddInv (k0Mk (.obj true)) := by
  intro E u
  let compC : ∀ C : WaldCat, AbHom (K0Group C) (E.val C) := fun C =>
    k0Lift (E.val C) (fun X => (E.map (evalObj C X)).toFun u)
      (by
        apply ab_add_self_eq_self (E.val C)
        have hseq : ExactSeqOfFunctors (evalObj C C.zeroObj) (evalObj C C.zeroObj) (evalObj C C.zeroObj) :=
          { seq := fun _ => C.zeroSeq
            seq_src := fun | false => C.zeroSeq_src | true => C.zeroSeq_src
            seq_mid := fun | false => C.zeroSeq_mid | true => C.zeroSeq_mid
            seq_tgt := fun | false => C.zeroSeq_tgt | true => C.zeroSeq_tgt }
        exact E.waldhausen_additivity hseq u)
      (fun f hf => E.map_weq (evalObjNatWeq f hf) u)
      (fun s => E.waldhausen_additivity (evalObjExactSeq s) u)
  constructor
  · refine ⟨{ comp := compC, naturality := ?_ }, ?_⟩
    · intro C D F x
      apply (k0_isUsual C).univ_unique (E.val D)
        (abHomComp (compC D) (k0Map F)) (abHomComp (E.map F) (compC C))
      · intro X
        change (E.map (evalObj D (F.mapObj X))).toFun u =
               (E.map F).toFun ((E.map (evalObj C X)).toFun u)
        rw [← E.map_comp]
        exact (E.map_weq (compEvalObjNatWeq F X) u).symm
    · change (E.map (evalObj PointWald true)).toFun u = u
      rw [E.map_weq evalObjPointTrueWeq u, E.map_id]
  · intro η₁ η₂ h₁ h₂ C x
    apply (k0_isUsual C).univ_unique (E.val C) (η₁.comp C) (η₂.comp C)
    intro X
    let pt : (K0AddInv.val PointWald).Carrier := k0Mk (.obj true)
    change (η₁.comp C).toFun ((K0AddInv.map (evalObj C X)).toFun pt) =
           (η₂.comp C).toFun ((K0AddInv.map (evalObj C X)).toFun pt)
    rw [η₁.naturality, η₂.naturality, h₁, h₂]

private theorem clause1_universal_k0 :
    (∃ (U : AdditiveInvariant) (u₀ : (U.val PointWald).Carrier),
        IsUniversalAdditiveInvariant U u₀) ∧
    (∀ C : WaldCat, ∃ G : AbGroup, Nonempty (IsUsualK0 C G)) ∧
    (∀ (U : AdditiveInvariant) (u₀ : (U.val PointWald).Carrier),
        IsUniversalAdditiveInvariant U u₀ →
        ∀ (C : WaldCat) (G : AbGroup) (hG : IsUsualK0 C G),
          ∃ iso : AbIso (U.val C) G,
            ∀ X : C.Obj, iso.fwd.toFun ((U.map (evalObj C X)).toFun u₀) = hG.cls X) := by
  refine ⟨⟨K0AddInv, k0Mk (.obj true), k0AddInv_universal⟩,
          fun C => ⟨K0Group C, ⟨k0_isUsual C⟩⟩, ?_⟩
  intro U u₀ hU C G hG
  rcases (hU K0AddInv (k0Mk (.obj true))).1 with ⟨η, hη⟩
  rcases (k0AddInv_universal U u₀).1 with ⟨θ, hθ⟩
  have hcomp_id_U : ∀ (D : WaldCat) (x : (U.val D).Carrier),
      (θ.comp D).toFun ((η.comp D).toFun x) = x := by
    let θη : AddInvNatTrans U U :=
      { comp := fun D => abHomComp (θ.comp D) (η.comp D)
        naturality := fun F x => by dsimp [abHomComp]; rw [η.naturality, θ.naturality] }
    let idU : AddInvNatTrans U U :=
      { comp := fun D => { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        naturality := fun _ _ => rfl }
    exact (hU U u₀).2 θη idU (by dsimp [θη, abHomComp]; rw [hη, hθ]) rfl
  have hcomp_id_K : ∀ (D : WaldCat) (y : (K0Group D).Carrier),
      (η.comp D).toFun ((θ.comp D).toFun y) = y := by
    let ηθ : AddInvNatTrans K0AddInv K0AddInv :=
      { comp := fun D => abHomComp (η.comp D) (θ.comp D)
        naturality := fun F x => by dsimp [abHomComp]; rw [θ.naturality, η.naturality] }
    let idK : AddInvNatTrans K0AddInv K0AddInv :=
      { comp := fun D => { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        naturality := fun _ _ => rfl }
    exact (k0AddInv_universal K0AddInv (k0Mk (.obj true))).2 ηθ idK
      (by dsimp [ηθ, abHomComp]; rw [hθ, hη]) rfl
  let isoUK : AbIso (U.val C) (K0Group C) :=
    { fwd := η.comp C, bwd := θ.comp C, bwd_fwd := hcomp_id_U C, fwd_bwd := hcomp_id_K C }
  rcases (k0_isUsual C).univ_exists G hG.cls hG.cls_zero hG.cls_weq hG.cls_cof with ⟨fKG, hfKG⟩
  rcases hG.univ_exists (K0Group C) (k0_isUsual C).cls (k0_isUsual C).cls_zero
    (k0_isUsual C).cls_weq (k0_isUsual C).cls_cof with ⟨fGK, hfGK⟩
  let isoKG : AbIso (K0Group C) G :=
    { fwd := fKG
      bwd := fGK
      bwd_fwd := (k0_isUsual C).univ_unique (K0Group C) (abHomComp fGK fKG)
        { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        (fun X => by dsimp [abHomComp]; rw [hfKG, hfGK])
      fwd_bwd := hG.univ_unique G (abHomComp fKG fGK)
        { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        (fun X => by dsimp [abHomComp]; rw [hfGK, hfKG]) }
  refine ⟨abIsoComp isoKG isoUK, fun X => ?_⟩
  dsimp [abIsoComp, abHomComp, isoUK, isoKG]
  rw [η.naturality, hη]
  exact hfKG X

/-! ## Section 2: Matrix Algebra & Clause 2 — `K_1(R)` from Waldhausen Additivity -/

private theorem matMul_id_left {R : Ring} {n : Nat} (A : Mat R n) :
    matMul (matId R n) A = A := by
  funext i k
  dsimp [matMul, matId]
  rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) i _
    (fun j hj => by rw [if_neg hj.symm, ring_zero_mul])]
  rw [if_pos rfl, R.one_mul]

private theorem matMul_id_right {R : Ring} {n : Nat} (A : Mat R n) :
    matMul A (matId R n) = A := by
  funext i k
  dsimp [matMul, matId]
  rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) k _
    (fun j hj => by rw [if_neg hj, ring_mul_zero])]
  rw [if_pos rfl, R.mul_one]

private theorem matMul_assoc {R : Ring} {n : Nat} (A B C : Mat R n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i l
  dsimp [matMul]
  have h1 : ∀ j : Fin n,
      R.mul (finSum R.zero R.add fun k => R.mul (A i k) (B k j)) (C j l) =
      finSum R.zero R.add fun k => R.mul (R.mul (A i k) (B k j)) (C j l) := fun j =>
    finSum_map R.zero R.add R.zero R.add (fun x => R.mul x (C j l))
      (ring_zero_mul R _) (fun x y => R.right_distrib x y _) _
  have h2 : ∀ k : Fin n,
      R.mul (A i k) (finSum R.zero R.add fun j => R.mul (B k j) (C j l)) =
      finSum R.zero R.add fun j => R.mul (A i k) (R.mul (B k j) (C j l)) := fun k =>
    finSum_map R.zero R.add R.zero R.add (R.mul (A i k))
      (ring_mul_zero R _) (fun x y => R.left_distrib _ x y) _
  rw [finSum_congr R.zero R.add h1, finSum_congr R.zero R.add h2,
      finSum_swap R.zero R.add R.add_assoc R.add_comm R.zero_add]
  exact finSum_congr R.zero R.add fun k =>
    finSum_congr R.zero R.add fun j => R.mul_assoc (A i k) (B k j) (C j l)

private def glId (R : Ring) (n : Nat) : GLMatrix R n where
  val := matId R n
  inv := matId R n
  mul_inv := matMul_id_left (matId R n)
  inv_mul := matMul_id_left (matId R n)

private def glMul {R : Ring} {n : Nat} (A B : GLMatrix R n) : GLMatrix R n where
  val := matMul A.val B.val
  inv := matMul B.inv A.inv
  mul_inv := by
    rw [matMul_assoc, ← matMul_assoc B.val B.inv A.inv, B.mul_inv, matMul_id_left, A.mul_inv]
  inv_mul := by
    rw [matMul_assoc, ← matMul_assoc A.inv A.val B.val, A.inv_mul, matMul_id_left, B.inv_mul]

private def glInv {R : Ring} {n : Nat} (A : GLMatrix R n) : GLMatrix R n where
  val := A.inv
  inv := A.val
  mul_inv := A.inv_mul
  inv_mul := A.mul_inv

/-- Permutation matrix `P_σ` with `(P_σ)_{i, j} = δ_{σ(i), j}`. -/
private def glPerm (R : Ring) {n : Nat} (σ : Equiv (Fin n) (Fin n)) : GLMatrix R n where
  val i j := if σ i = j then R.one else R.zero
  inv i j := if σ.symm i = j then R.one else R.zero
  mul_inv := by
    funext i k
    dsimp [matMul, matId]
    rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) (σ i) _
      (fun j hj => by rw [if_neg hj.symm, ring_zero_mul])]
    rw [if_pos rfl, R.one_mul, σ.symm_apply_apply]
  inv_mul := by
    funext i k
    dsimp [matMul, matId]
    rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) (σ.symm i) _
      (fun j hj => by rw [if_neg hj.symm, ring_zero_mul])]
    rw [if_pos rfl, R.one_mul, σ.apply_symm_apply]

/-- Conjugation by a permutation matrix: `(P_σ * A * P_σ⁻¹)_{i, k} = A_{σ i, σ k}`. -/
private theorem glPerm_conj {R : Ring} {n : Nat} (σ : Equiv (Fin n) (Fin n))
    (A : GLMatrix R n) (i k : Fin n) :
    (glMul (glMul (glPerm R σ) A) (glInv (glPerm R σ))).val i k = A.val (σ i) (σ k) := by
  dsimp [glMul, glInv, glPerm, matMul]
  rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) (σ k) _
    (fun j hj => by
      have hne : σ.symm j ≠ k := fun he => hj (by rw [← he, σ.apply_symm_apply])
      rw [if_neg hne, ring_mul_zero])]
  rw [if_pos (σ.symm_apply_apply k), R.mul_one]
  rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) (σ i) _
    (fun j hj => by rw [if_neg hj.symm, ring_zero_mul])]
  rw [if_pos rfl, R.one_mul]

/-- Stabilization `diag(A, 1) ∈ GL_{n+1}(R)`. -/
private def glStab {R : Ring} {n : Nat} (A : GLMatrix R n) : GLMatrix R (n + 1) where
  val i j :=
    if hi : i.1 < n then
      if hj : j.1 < n then A.val ⟨i.1, hi⟩ ⟨j.1, hj⟩ else R.zero
    else
      if j.1 < n then R.zero else R.one
  inv i j :=
    if hi : i.1 < n then
      if hj : j.1 < n then A.inv ⟨i.1, hi⟩ ⟨j.1, hj⟩ else R.zero
    else
      if j.1 < n then R.zero else R.one
  mul_inv := by
    funext i k
    dsimp [matMul, matId, finSum]
    rcases Decidable.em (i.1 < n) with hi | hi
    · rcases Decidable.em (k.1 < n) with hk | hk
      · rw [dif_pos hi, dif_neg (Nat.lt_irrefl n), ring_zero_mul, ring_add_zero]
        rw [finSum_congr R.zero R.add (g := fun j : Fin n => R.mul (A.val ⟨i.1, hi⟩ j) (A.inv j ⟨k.1, hk⟩))
          (fun j => by rw [dif_pos hi, if_pos j.2, if_pos j.2, dif_pos hk])]
        change matMul A.val A.inv ⟨i.1, hi⟩ ⟨k.1, hk⟩ = if i = k then R.one else R.zero
        rw [A.mul_inv]; dsimp [matId]
        rcases Decidable.em (i = k) with rfl | hne
        · rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hne]; apply if_neg; intro he; exact hne (Fin.ext (by injection he))
      · have hne : i ≠ k := fun he => hk (he ▸ hi)
        rw [dif_pos hi, dif_neg (Nat.lt_irrefl n), ring_zero_mul, ring_add_zero, if_neg hne]
        exact finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j => by
          rw [dif_neg hk, if_pos j.2, if_pos j.2, ring_mul_zero])
    · have hin : i.1 = n := Nat.le_antisymm (Nat.le_of_lt_succ i.2) (Nat.le_of_not_lt hi)
      rcases Decidable.em (k.1 < n) with hk | hk
      · have hne : i ≠ k := fun he => hi (he ▸ hk)
        rw [dif_neg hi, if_neg (Nat.lt_irrefl n), dif_neg (Nat.lt_irrefl n), if_pos hk,
            ring_mul_zero, ring_add_zero, if_neg hne]
        exact finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j => by
          rw [dif_neg hi, if_pos j.2, ring_zero_mul])
      · have hkn : k.1 = n := Nat.le_antisymm (Nat.le_of_lt_succ k.2) (Nat.le_of_not_lt hk)
        have hik : i = k := Fin.ext (hin.trans hkn.symm)
        rw [dif_neg hi, if_neg (Nat.lt_irrefl n), dif_neg (Nat.lt_irrefl n), if_neg hk,
            R.one_mul, if_pos hik]
        rw [finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j => by
          rw [dif_neg hi, if_pos j.2, ring_zero_mul]), R.zero_add]
  inv_mul := by
    funext i k
    dsimp [matMul, matId, finSum]
    rcases Decidable.em (i.1 < n) with hi | hi
    · rcases Decidable.em (k.1 < n) with hk | hk
      · rw [dif_pos hi, dif_neg (Nat.lt_irrefl n), ring_zero_mul, ring_add_zero]
        rw [finSum_congr R.zero R.add (g := fun j : Fin n => R.mul (A.inv ⟨i.1, hi⟩ j) (A.val j ⟨k.1, hk⟩))
          (fun j => by rw [dif_pos hi, if_pos j.2, if_pos j.2, dif_pos hk])]
        change matMul A.inv A.val ⟨i.1, hi⟩ ⟨k.1, hk⟩ = if i = k then R.one else R.zero
        rw [A.inv_mul]; dsimp [matId]
        rcases Decidable.em (i = k) with rfl | hne
        · rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hne]; apply if_neg; intro he; exact hne (Fin.ext (by injection he))
      · have hne : i ≠ k := fun he => hk (he ▸ hi)
        rw [dif_pos hi, dif_neg (Nat.lt_irrefl n), ring_zero_mul, ring_add_zero, if_neg hne]
        exact finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j => by
          rw [dif_neg hk, if_pos j.2, if_pos j.2, ring_mul_zero])
    · have hin : i.1 = n := Nat.le_antisymm (Nat.le_of_lt_succ i.2) (Nat.le_of_not_lt hi)
      rcases Decidable.em (k.1 < n) with hk | hk
      · have hne : i ≠ k := fun he => hi (he ▸ hk)
        rw [dif_neg hi, if_neg (Nat.lt_irrefl n), dif_neg (Nat.lt_irrefl n), if_pos hk,
            ring_mul_zero, ring_add_zero, if_neg hne]
        exact finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j => by
          rw [dif_neg hi, if_pos j.2, ring_zero_mul])
      · have hkn : k.1 = n := Nat.le_antisymm (Nat.le_of_lt_succ k.2) (Nat.le_of_not_lt hk)
        have hik : i = k := Fin.ext (hin.trans hkn.symm)
        rw [dif_neg hi, if_neg (Nat.lt_irrefl n), dif_neg (Nat.lt_irrefl n), if_neg hk,
            R.one_mul, if_pos hik]
        rw [finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j => by
          rw [dif_neg hi, if_pos j.2, ring_zero_mul]), R.zero_add]

/-- Elementary matrix `I_n + r · E_{p,q}` in `GL_n(R)`. -/
private def glElem {R : Ring} {n : Nat} (p q : Fin n) (hne : p ≠ q) (r : R.Carrier) :
    GLMatrix R n where
  val i j := if i = p ∧ j = q then r else if i = j then R.one else R.zero
  inv i j := if i = p ∧ j = q then R.neg r else if i = j then R.one else R.zero
  mul_inv := by
    funext i k
    dsimp [matMul, matId]
    rcases Decidable.em (i = p) with rfl | hip
    · have hsum : ∀ j : Fin n,
          R.mul (if i = i ∧ j = q then r else if i = j then R.one else R.zero)
                (if j = i ∧ k = q then R.neg r else if j = k then R.one else R.zero) =
          R.add (if j = q then R.mul r (if q = i ∧ k = q then R.neg r else if q = k then R.one else R.zero) else R.zero)
                (if j = i then R.mul R.one (if i = i ∧ k = q then R.neg r else if i = k then R.one else R.zero) else R.zero) := by
        intro j
        rcases Decidable.em (j = q) with rfl | hjq
        · rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_neg hne.symm, ring_add_zero]
        · rcases Decidable.em (j = i) with rfl | hji
          · rw [if_neg (fun h => hjq h.2), if_pos rfl, if_neg hjq, if_pos rfl, R.zero_add]
          · rw [if_neg (fun h => hjq h.2), if_neg (fun h => hji h.symm), if_neg hjq, if_neg hji,
                ring_zero_mul, R.zero_add]
      rw [finSum_congr R.zero R.add hsum,
          finSum_add R.zero R.add R.add_assoc R.add_comm R.zero_add,
          finSum_single R.zero R.add R.zero_add (ring_add_zero R) q _ (fun j hj => if_neg hj),
          finSum_single R.zero R.add R.zero_add (ring_add_zero R) i _ (fun j hj => if_neg hj),
          if_pos rfl, if_pos rfl, if_neg (fun h => hne h.1.symm), R.one_mul]
      rcases Decidable.em (k = q) with rfl | hkq
      · rw [if_pos rfl, R.mul_one, if_pos ⟨rfl, rfl⟩, R.add_neg, if_neg hne]
      · rw [if_neg (fun h => hkq h.symm), ring_mul_zero, R.zero_add, if_neg (fun h => hkq h.2)]
    · rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) i _ (fun j hj => by
        rw [if_neg (fun h => hip h.1), if_neg (fun h => hj h.symm), ring_zero_mul])]
      rw [if_neg (fun h => hip h.1), if_pos rfl, R.one_mul, if_neg (fun h => hip h.1)]
  inv_mul := by
    funext i k
    dsimp [matMul, matId]
    rcases Decidable.em (i = p) with rfl | hip
    · have hsum : ∀ j : Fin n,
          R.mul (if i = i ∧ j = q then R.neg r else if i = j then R.one else R.zero)
                (if j = i ∧ k = q then r else if j = k then R.one else R.zero) =
          R.add (if j = q then R.mul (R.neg r) (if q = i ∧ k = q then r else if q = k then R.one else R.zero) else R.zero)
                (if j = i then R.mul R.one (if i = i ∧ k = q then r else if i = k then R.one else R.zero) else R.zero) := by
        intro j
        rcases Decidable.em (j = q) with rfl | hjq
        · rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_neg hne.symm, ring_add_zero]
        · rcases Decidable.em (j = i) with rfl | hji
          · rw [if_neg (fun h => hjq h.2), if_pos rfl, if_neg hjq, if_pos rfl, R.zero_add]
          · rw [if_neg (fun h => hjq h.2), if_neg (fun h => hji h.symm), if_neg hjq, if_neg hji,
                ring_zero_mul, R.zero_add]
      rw [finSum_congr R.zero R.add hsum,
          finSum_add R.zero R.add R.add_assoc R.add_comm R.zero_add,
          finSum_single R.zero R.add R.zero_add (ring_add_zero R) q _ (fun j hj => if_neg hj),
          finSum_single R.zero R.add R.zero_add (ring_add_zero R) i _ (fun j hj => if_neg hj),
          if_pos rfl, if_pos rfl, if_neg (fun h => hne h.1.symm), R.one_mul]
      rcases Decidable.em (k = q) with rfl | hkq
      · rw [if_pos rfl, R.mul_one, if_pos ⟨rfl, rfl⟩, ring_neg_add, if_neg hne]
      · rw [if_neg (fun h => hkq h.symm), ring_mul_zero, R.zero_add, if_neg (fun h => hkq h.2)]
    · rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) i _ (fun j hj => by
        rw [if_neg (fun h => hip h.1), if_neg (fun h => hj h.symm), ring_zero_mul])]
      rw [if_neg (fun h => hip h.1), if_pos rfl, R.one_mul, if_neg (fun h => hip h.1)]

private theorem ring_neg_zero (R : Ring) : R.neg R.zero = R.zero := by
  have h := R.add_neg R.zero; rw [R.zero_add] at h; exact h

private theorem ring_neg_add_distrib (R : Ring) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) :=
  ab_neg_add_distrib
    { Carrier := R.Carrier, zero := R.zero, add := R.add, neg := R.neg,
      add_assoc := R.add_assoc, add_comm := R.add_comm,
      zero_add := R.zero_add, add_neg := R.add_neg } a b

/-- Block upper-triangular matrix `[[A, B], [0, C]] ∈ GL_{m+k}(R)`. -/
private def glBlockUpper {R : Ring} {m k : Nat}
    (A : GLMatrix R m) (B : Fin m → Fin k → R.Carrier) (C : GLMatrix R k) :
    GLMatrix R (m + k) where
  val i j :=
    if hi : i.1 < m then
      if hj : j.1 < m then A.val ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else B ⟨i.1, hi⟩ ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
    else
      if hj : j.1 < m then R.zero
      else C.val ⟨i.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
                 ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
  inv i j :=
    if hi : i.1 < m then
      if hj : j.1 < m then A.inv ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else R.neg (finSum R.zero R.add fun p : Fin m =>
        R.mul (A.inv ⟨i.1, hi⟩ p)
              (finSum R.zero R.add fun q : Fin k =>
                R.mul (B p q) (C.inv q ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩)))
    else
      if hj : j.1 < m then R.zero
      else C.inv ⟨i.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
                 ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
  mul_inv := by
    funext i l
    dsimp [matMul, matId]
    rw [finSum_split R.zero R.add R.add_assoc (ring_add_zero R) m k]
    rcases Decidable.em (i.1 < m) with hi | hi
    · rcases Decidable.em (l.1 < m) with hl | hl
      · rw [finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j : Fin k => by
          dsimp; rw [dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)), dif_pos hl, ring_mul_zero]),
          ring_add_zero]
        rw [finSum_congr R.zero R.add (g := fun j : Fin m => R.mul (A.val ⟨i.1, hi⟩ j) (A.inv j ⟨l.1, hl⟩))
          (fun j => by dsimp; rw [dif_pos hi, dif_pos j.2, dif_pos j.2, dif_pos hl])]
        change matMul A.val A.inv ⟨i.1, hi⟩ ⟨l.1, hl⟩ = if i = l then R.one else R.zero
        rw [A.mul_inv]; dsimp [matId]
        rcases Decidable.em (i = l) with rfl | hne
        · rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hne]; apply if_neg; intro he; exact hne (Fin.ext (by injection he))
      · have hne : i ≠ l := fun he => hl (he ▸ hi)
        rw [if_neg hne]
        let l' : Fin k := ⟨l.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hl) l.2⟩
        rw [finSum_congr R.zero R.add
          (g := fun j : Fin m => R.neg (finSum R.zero R.add fun p : Fin m =>
            R.mul (R.mul (A.val ⟨i.1, hi⟩ j) (A.inv j p))
                  (finSum R.zero R.add fun q : Fin k => R.mul (B p q) (C.inv q l'))))
          (fun j => by
            dsimp [l']; rw [dif_pos hi, dif_pos j.2, dif_pos j.2, dif_neg hl, ring_mul_neg]
            congr 1
            rw [finSum_map R.zero R.add R.zero R.add (R.mul (A.val ⟨i.1, hi⟩ j))
                  (ring_mul_zero R _) (fun x y => R.left_distrib _ x y)]
            exact finSum_congr R.zero R.add fun p => (R.mul_assoc _ _ _).symm)]
        rw [← finSum_map R.zero R.add R.zero R.add R.neg (ring_neg_zero R) (ring_neg_add_distrib R),
            finSum_swap R.zero R.add R.add_assoc R.add_comm R.zero_add]
        rw [finSum_congr R.zero R.add
          (g := fun p : Fin m => R.mul (matId R m ⟨i.1, hi⟩ p)
            (finSum R.zero R.add fun q : Fin k => R.mul (B p q) (C.inv q l')))
          (fun p => by
            rw [← A.mul_inv]
            exact (finSum_map R.zero R.add R.zero R.add
              (fun x => R.mul x (finSum R.zero R.add fun q : Fin k => R.mul (B p q) (C.inv q l')))
              (ring_zero_mul R _) (fun x y => R.right_distrib x y _) _).symm)]
        rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) ⟨i.1, hi⟩ _ (fun p hp => by
              dsimp [matId]; rw [if_neg hp.symm, ring_zero_mul])]
        dsimp [matId]; rw [if_pos rfl, R.one_mul]
        have hright : finSum R.zero R.add (fun j : Fin k =>
            R.mul (if hi' : i.1 < m then if hj' : m + j.1 < m then A.val ⟨i.1, hi'⟩ ⟨m + j.1, hj'⟩
                    else B ⟨i.1, hi'⟩ ⟨m + j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj') (Nat.add_lt_add_left j.2 m)⟩
                  else if hj' : m + j.1 < m then R.zero
                    else C.val ⟨i.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi') i.2⟩
                               ⟨m + j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj') (Nat.add_lt_add_left j.2 m)⟩)
                  (if hj' : m + j.1 < m then
                    if hl' : l.1 < m then A.inv ⟨m + j.1, hj'⟩ ⟨l.1, hl'⟩
                    else R.neg (finSum R.zero R.add fun p : Fin m =>
                      R.mul (A.inv ⟨m + j.1, hj'⟩ p)
                            (finSum R.zero R.add fun q : Fin k => R.mul (B p q) (C.inv q ⟨l.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hl') l.2⟩)))
                  else if hl' : l.1 < m then R.zero
                    else C.inv ⟨m + j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj') (Nat.add_lt_add_left j.2 m)⟩
                               ⟨l.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hl') l.2⟩)) =
            finSum R.zero R.add fun q : Fin k => R.mul (B ⟨i.1, hi⟩ q) (C.inv q l') :=
          finSum_congr R.zero R.add fun j => by
            dsimp [l']
            rw [dif_pos hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)),
                dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)), dif_neg hl]
            have hsub : (⟨m + j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt (Nat.not_lt.mpr (Nat.le_add_right m j.1))) (Nat.add_lt_add_left j.2 m)⟩ : Fin k) = j :=
              Fin.ext (Nat.add_sub_cancel_left m j.1)
            rw [hsub]
        rw [hright]
        exact ring_neg_add R _
    · rw [finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j : Fin m => by
        dsimp; rw [dif_neg hi, dif_pos j.2, ring_zero_mul]), R.zero_add]
      rcases Decidable.em (l.1 < m) with hl | hl
      · have hne : i ≠ l := fun he => hi (he ▸ hl)
        rw [if_neg hne]
        exact finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j : Fin k => by
          dsimp; rw [dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)), dif_pos hl, ring_mul_zero])
      · let i' : Fin k := ⟨i.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
        let l' : Fin k := ⟨l.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hl) l.2⟩
        rw [finSum_congr R.zero R.add (g := fun j : Fin k => R.mul (C.val i' j) (C.inv j l'))
          (fun j => by
            dsimp [i', l']
            rw [dif_neg hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)),
                dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)), dif_neg hl]
            have hsub : (⟨m + j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt (Nat.not_lt.mpr (Nat.le_add_right m j.1))) (Nat.add_lt_add_left j.2 m)⟩ : Fin k) = j :=
              Fin.ext (Nat.add_sub_cancel_left m j.1)
            rw [hsub])]
        change matMul C.val C.inv i' l' = if i = l then R.one else R.zero
        rw [C.mul_inv]; dsimp [matId, i', l']
        rcases Decidable.em (i = l) with rfl | hne
        · rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hne, if_neg (fun he => hne (Fin.ext (by
            have hv : i.1 - m = l.1 - m := congrArg Fin.val he; omega)))]
  inv_mul := by
    funext i l
    dsimp [matMul, matId]
    rw [finSum_split R.zero R.add R.add_assoc (ring_add_zero R) m k]
    rcases Decidable.em (i.1 < m) with hi | hi
    · rcases Decidable.em (l.1 < m) with hl | hl
      · rw [finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j : Fin k => by
          dsimp; rw [dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)), dif_pos hl, ring_mul_zero]),
          ring_add_zero]
        rw [finSum_congr R.zero R.add (g := fun j : Fin m => R.mul (A.inv ⟨i.1, hi⟩ j) (A.val j ⟨l.1, hl⟩))
          (fun j => by dsimp; rw [dif_pos hi, dif_pos j.2, dif_pos j.2, dif_pos hl])]
        change matMul A.inv A.val ⟨i.1, hi⟩ ⟨l.1, hl⟩ = if i = l then R.one else R.zero
        rw [A.inv_mul]; dsimp [matId]
        rcases Decidable.em (i = l) with rfl | hne
        · rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hne]; apply if_neg; intro he; exact hne (Fin.ext (by injection he))
      · have hne : i ≠ l := fun he => hl (he ▸ hi)
        rw [if_neg hne]
        let l' : Fin k := ⟨l.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hl) l.2⟩
        rw [finSum_congr R.zero R.add (g := fun p : Fin m => R.mul (A.inv ⟨i.1, hi⟩ p) (B p l'))
          (fun j => by dsimp [l']; rw [dif_pos hi, dif_pos j.2, dif_pos j.2, dif_neg hl])]
        rw [finSum_congr R.zero R.add
          (g := fun j : Fin k => R.neg (finSum R.zero R.add fun p : Fin m =>
            R.mul (A.inv ⟨i.1, hi⟩ p)
              (finSum R.zero R.add fun q : Fin k => R.mul (B p q) (R.mul (C.inv q j) (C.val j l')))))
          (fun j => by
            dsimp [l']
            rw [dif_pos hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)),
                dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)), dif_neg hl, ring_neg_mul]
            congr 1
            have hsub : (⟨m + j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt (Nat.not_lt.mpr (Nat.le_add_right m j.1))) (Nat.add_lt_add_left j.2 m)⟩ : Fin k) = j :=
              Fin.ext (Nat.add_sub_cancel_left m j.1)
            rw [hsub, finSum_map R.zero R.add R.zero R.add (fun x => R.mul x (C.val j l'))
                  (ring_zero_mul R _) (fun x y => R.right_distrib x y _)]
            exact finSum_congr R.zero R.add fun p => by
              rw [R.mul_assoc, finSum_map R.zero R.add R.zero R.add (fun x => R.mul x (C.val j l'))
                    (ring_zero_mul R _) (fun x y => R.right_distrib x y _)]
              congr 1
              exact finSum_congr R.zero R.add fun q => R.mul_assoc _ _ _)]
        rw [← finSum_map R.zero R.add R.zero R.add R.neg (ring_neg_zero R) (ring_neg_add_distrib R)]
        have hswap : finSum R.zero R.add (fun j : Fin k =>
            finSum R.zero R.add fun p : Fin m =>
              R.mul (A.inv ⟨i.1, hi⟩ p)
                (finSum R.zero R.add fun q : Fin k => R.mul (B p q) (R.mul (C.inv q j) (C.val j l')))) =
            finSum R.zero R.add fun p : Fin m => R.mul (A.inv ⟨i.1, hi⟩ p) (B p l') := by
          rw [finSum_swap R.zero R.add R.add_assoc R.add_comm R.zero_add]
          exact finSum_congr R.zero R.add fun p => by
            rw [← finSum_map R.zero R.add R.zero R.add (R.mul (A.inv ⟨i.1, hi⟩ p))
                  (ring_mul_zero R _) (fun x y => R.left_distrib _ x y)]
            congr 1
            rw [finSum_swap R.zero R.add R.add_assoc R.add_comm R.zero_add]
            rw [finSum_congr R.zero R.add (g := fun q : Fin k => R.mul (B p q) (matId R k q l'))
              (fun q => by
                rw [← C.inv_mul]
                exact (finSum_map R.zero R.add R.zero R.add (R.mul (B p q))
                  (ring_mul_zero R _) (fun x y => R.left_distrib _ x y) _).symm)]
            rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) l' _ (fun q hq' => by
                  dsimp [matId]; rw [if_neg hq', ring_mul_zero])]
            dsimp [matId]; rw [if_pos rfl, R.mul_one]
        rw [hswap]
        exact R.add_neg _
    · rw [finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j : Fin m => by
        dsimp; rw [dif_neg hi, dif_pos j.2, ring_zero_mul]), R.zero_add]
      rcases Decidable.em (l.1 < m) with hl | hl
      · have hne : i ≠ l := fun he => hi (he ▸ hl)
        rw [if_neg hne]
        exact finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun j : Fin k => by
          dsimp; rw [dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)), dif_pos hl, ring_mul_zero])
      · let i' : Fin k := ⟨i.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
        let l' : Fin k := ⟨l.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hl) l.2⟩
        rw [finSum_congr R.zero R.add (g := fun j : Fin k => R.mul (C.inv i' j) (C.val j l'))
          (fun j => by
            dsimp [i', l']
            rw [dif_neg hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)),
                dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j.1)), dif_neg hl]
            have hsub : (⟨m + j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt (Nat.not_lt.mpr (Nat.le_add_right m j.1))) (Nat.add_lt_add_left j.2 m)⟩ : Fin k) = j :=
              Fin.ext (Nat.add_sub_cancel_left m j.1)
            rw [hsub])]
        change matMul C.inv C.val i' l' = if i = l then R.one else R.zero
        rw [C.inv_mul]; dsimp [matId, i', l']
        rcases Decidable.em (i = l) with rfl | hne
        · rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hne, if_neg (fun he => hne (Fin.ext (by
            have hv : i.1 - m = l.1 - m := congrArg Fin.val he; omega)))]


/-- Cast a `GLMatrix R a` along `a = b`. -/
private def glCast {R : Ring} {a b : Nat} (h : a = b) (A : GLMatrix R a) : GLMatrix R b :=
  h ▸ A

private theorem glCast_val {R : Ring} {a b : Nat} (h : a = b) (A : GLMatrix R a) (i j : Fin b) :
    (glCast h A).val i j = A.val ⟨i.1, h ▸ i.2⟩ ⟨j.1, h ▸ j.2⟩ := by
  cases h; rfl

/-- Transposition on `Fin n` swapping `a` and `b`. -/
private def swapFin {n : Nat} (a b : Fin n) : Equiv (Fin n) (Fin n) where
  toFun x := if x = a then b else if x = b then a else x
  invFun x := if x = a then b else if x = b then a else x
  left_inv x := by
    dsimp only
    rcases Decidable.em (x = a) with rfl | hxa
    · rw [if_pos rfl]
      rcases Decidable.em (b = x) with rfl | hba
      · rw [if_pos rfl]
      · rw [if_neg hba, if_pos rfl]
    · rw [if_neg hxa]
      rcases Decidable.em (x = b) with rfl | hxb
      · rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hxb, if_neg hxa, if_neg hxb]
  right_inv x := by
    dsimp only
    rcases Decidable.em (x = a) with rfl | hxa
    · rw [if_pos rfl]
      rcases Decidable.em (b = x) with rfl | hba
      · rw [if_pos rfl]
      · rw [if_neg hba, if_pos rfl]
    · rw [if_neg hxa]
      rcases Decidable.em (x = b) with rfl | hxb
      · rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hxb, if_neg hxa, if_neg hxb]

/-- Block-swap permutation on `Fin (m + k)` sending `[0..m)` to `[k..k+m)` and `[m..m+k)` to `[0..k)`. -/
private def blockSwap (m k : Nat) : Equiv (Fin (m + k)) (Fin (m + k)) where
  toFun i :=
    if hi : i.1 < m then
      ⟨k + i.1, by omega⟩
    else
      ⟨i.1 - m, by omega⟩
  invFun j :=
    if hj : j.1 < k then
      ⟨m + j.1, by omega⟩
    else
      ⟨j.1 - k, by omega⟩
  left_inv i := by
    dsimp only
    rcases Decidable.em (i.1 < m) with hi | hi
    · rw [dif_pos hi]; dsimp only; rw [dif_neg (by omega)]
      exact Fin.ext (by dsimp only; omega)
    · rw [dif_neg hi]; dsimp only; rw [dif_pos (by omega)]
      exact Fin.ext (by dsimp only; omega)
  right_inv j := by
    dsimp only
    rcases Decidable.em (j.1 < k) with hj | hj
    · rw [dif_pos hj]; dsimp only; rw [dif_neg (by omega)]
      exact Fin.ext (by dsimp only; omega)
    · rw [dif_neg hj]; dsimp only; rw [dif_pos (by omega)]
      exact Fin.ext (by dsimp only; omega)

/-! ### `K_1(R)` Quotient Construction and Equivalence `IsUsualK1 ↔ IsAdditiveK1` -/

private inductive K1Expr (R : Ring) : Type
  | zero
  | gen {n : Nat} (A : GLMatrix R n)
  | add (x y : K1Expr R)
  | neg (x : K1Expr R)

private inductive K1Rel (R : Ring) : K1Expr R → K1Expr R → Prop
  | add_assoc (a b c : K1Expr R) : K1Rel R (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b : K1Expr R) : K1Rel R (.add a b) (.add b a)
  | zero_add (a : K1Expr R) : K1Rel R (.add .zero a) a
  | add_neg (a : K1Expr R) : K1Rel R (.add a (.neg a)) .zero
  | add_cong_l {a a' : K1Expr R} (b : K1Expr R) : K1Rel R a a' → K1Rel R (.add a b) (.add a' b)
  | add_cong_r (a : K1Expr R) {b b' : K1Expr R} : K1Rel R b b' → K1Rel R (.add a b) (.add a b')
  | neg_cong {a a' : K1Expr R} : K1Rel R a a' → K1Rel R (.neg a) (.neg a')
  | eq_val {n : Nat} (A B : GLMatrix R n) : A.val = B.val → K1Rel R (.gen A) (.gen B)
  | mul {n : Nat} (A B C : GLMatrix R n) : IsGLMul A B C → K1Rel R (.gen C) (.add (.gen A) (.gen B))
  | stab {n : Nat} (A : GLMatrix R n) (B : GLMatrix R (n + 1)) : IsGLStab A B → K1Rel R (.gen B) (.gen A)
  | elem {n : Nat} (p q : Fin n) (hne : p ≠ q) (r : R.Carrier) (E : GLMatrix R n) :
      IsElemMat p q hne r E → K1Rel R (.gen E) .zero

private def K1Quot (R : Ring) : Type := Quot (K1Rel R)

private def k1Mk {R : Ring} (e : K1Expr R) : K1Quot R := Quot.mk (K1Rel R) e

private def k1Add {R : Ring} : K1Quot R → K1Quot R → K1Quot R :=
  Quot.lift (fun a => Quot.lift (fun b => k1Mk (.add a b))
    (fun _ _ h => Quot.sound (.add_cong_r a h)))
    (fun _ _ h => funext fun y => by
      induction y using Quot.ind with | _ b =>
      exact Quot.sound (.add_cong_l b h))

private def k1Neg {R : Ring} : K1Quot R → K1Quot R :=
  Quot.lift (fun a => k1Mk (.neg a)) (fun _ _ h => Quot.sound (.neg_cong h))

private def K1Group (R : Ring) : AbGroup where
  Carrier := K1Quot R
  zero := k1Mk .zero
  add := k1Add
  neg := k1Neg
  add_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact Quot.sound (.add_assoc a b c)
  add_comm a b := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact Quot.sound (.add_comm a b)
  zero_add a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (.zero_add a)
  add_neg a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (.add_neg a)

private def k1Cls {R : Ring} {n : Nat} (A : GLMatrix R n) : (K1Group R).Carrier :=
  k1Mk (.gen A)

private def k1EvalExpr {R : Ring} (H : AbGroup) (φ : ∀ {n}, GLMatrix R n → H.Carrier) :
    K1Expr R → H.Carrier
  | .zero => H.zero
  | .gen A => φ A
  | .add x y => H.add (k1EvalExpr H φ x) (k1EvalExpr H φ y)
  | .neg x => H.neg (k1EvalExpr H φ x)

private theorem k1_isUsual (R : Ring) : IsUsualK1 R (K1Group R) (@k1Cls R) where
  cls_eq A B h := Quot.sound (.eq_val A B h)
  cls_mul A B C h := Quot.sound (.mul A B C h)
  cls_stab A B h := Quot.sound (.stab A B h)
  cls_elem p q hne r E h := Quot.sound (.elem p q hne r E h)
  univ_exists H φ heq hmul hstab helem := by
    have hresp : ∀ {a b : K1Expr R}, K1Rel R a b → k1EvalExpr H φ a = k1EvalExpr H φ b := by
      intro a b h
      induction h with
      | add_assoc a b c => exact H.add_assoc _ _ _
      | add_comm a b => exact H.add_comm _ _
      | zero_add a => exact H.zero_add _
      | add_neg a => exact H.add_neg _
      | add_cong_l b _ ih => exact congrArg (fun t => H.add t _) ih
      | add_cong_r a _ ih => exact congrArg (H.add _) ih
      | neg_cong _ ih => exact congrArg H.neg ih
      | eq_val A B h => exact heq A B h
      | mul A B C h => exact hmul A B C h
      | stab A B h => exact hstab A B h
      | elem p q hne r E h => exact helem p q hne r E h
    refine ⟨{
      toFun := Quot.lift (k1EvalExpr H φ) (fun _ _ h => hresp h)
      map_zero := rfl
      map_add := fun x y => by
        induction x using Quot.ind with | _ a =>
        induction y using Quot.ind with | _ b =>
        rfl
      map_neg := fun x => by
        induction x using Quot.ind with | _ a =>
        rfl
    }, fun _ => rfl⟩
  univ_unique H ψ₁ ψ₂ hgen x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => exact ψ₁.map_zero.trans ψ₂.map_zero.symm
    | gen A => exact hgen A
    | add x y ihx ihy =>
      exact (ψ₁.map_add (k1Mk x) (k1Mk y)).trans
        ((congrArg₂ H.add ihx ihy).trans (ψ₂.map_add (k1Mk x) (k1Mk y)).symm)
    | neg x ih =>
      exact (ψ₁.map_neg (k1Mk x)).trans
        ((congrArg H.neg ih).trans (ψ₂.map_neg (k1Mk x)).symm)

/-- Basic identities for any multiplicative `GL`-invariant into an abelian group. -/
private theorem gl_inv_id {R : Ring} (H : AbGroup) (φ : ∀ {n}, GLMatrix R n → H.Carrier)
    (hmul : ∀ {n} (A B C : GLMatrix R n), IsGLMul A B C → φ C = H.add (φ A) (φ B))
    (n : Nat) : φ (glId R n) = H.zero :=
  ab_add_self_eq_self H (hmul (glId R n) (glId R n) (glId R n) (matMul_id_left _).symm)

private theorem gl_inv_conj {R : Ring} (H : AbGroup) (φ : ∀ {n}, GLMatrix R n → H.Carrier)
    (hmul : ∀ {n} (A B C : GLMatrix R n), IsGLMul A B C → φ C = H.add (φ A) (φ B))
    {n : Nat} (P A : GLMatrix R n) :
    φ (glMul (glMul P A) (glInv P)) = φ A := by
  have h1 := hmul (glMul P A) (glInv P) (glMul (glMul P A) (glInv P)) rfl
  have h2 := hmul P A (glMul P A) rfl
  have hinv : H.add (φ P) (φ (glInv P)) = H.zero := by
    have h3 := hmul P (glInv P) (glId R n) P.mul_inv.symm
    rw [gl_inv_id H φ hmul n] at h3
    exact h3.symm
  rw [h1, h2, H.add_assoc, H.add_comm (φ A) (φ (glInv P)), ← H.add_assoc, hinv, H.zero_add]

private theorem gl_inv_cast {R : Ring} (H : AbGroup) (φ : ∀ {n}, GLMatrix R n → H.Carrier)
    {a b : Nat} (h : a = b) (A : GLMatrix R a) :
    φ (glCast h A) = φ A := by
  cases h; rfl

/-- Any `IsUsualK1`-compatible invariant satisfies Waldhausen block upper-triangular additivity. -/
private theorem gl_block_upper_of_usual {R : Ring} (H : AbGroup)
    (φ : ∀ {n}, GLMatrix R n → H.Carrier)
    (heq : ∀ {n} (A B : GLMatrix R n), A.val = B.val → φ A = φ B)
    (hmul : ∀ {n} (A B C : GLMatrix R n), IsGLMul A B C → φ C = H.add (φ A) (φ B))
    (hstab : ∀ {n} (A : GLMatrix R n) (B : GLMatrix R (n + 1)), IsGLStab A B → φ B = φ A)
    (helem : ∀ {n} (p q : Fin n) (hne : p ≠ q) (r : R.Carrier) (E : GLMatrix R n),
      IsElemMat p q hne r E → φ E = H.zero)
    {m k : Nat} (A : GLMatrix R m) (B : Fin m → Fin k → R.Carrier)
    (C : GLMatrix R k) (M : GLMatrix R (m + k)) (hM : IsBlockUpper A B C M) :
    φ M = H.add (φ A) (φ C) := by
  -- Step 1: Unipotent block upper-triangular matrix [[I_m, X], [0, I_k]] is a product of elementaries.
  have hunip : ∀ (X : Fin m → Fin k → R.Carrier),
      φ (glBlockUpper (glId R m) X (glId R k)) = H.zero := by
    have hrow : ∀ (s : Nat), s ≤ m → ∀ (X : Fin m → Fin k → R.Carrier),
        (∀ (p : Fin m) (q : Fin k), s ≤ p.1 → X p q = R.zero) →
        φ (glBlockUpper (glId R m) X (glId R k)) = H.zero := by
      intro s hs
      induction s with
      | zero =>
        intro X hX
        have hid : (glBlockUpper (glId R m) X (glId R k)).val = (glId R (m + k)).val := by
          funext i j
          dsimp [glBlockUpper, glId, matId]
          rcases Decidable.em (i.1 < m) with hi | hi
          · rcases Decidable.em (j.1 < m) with hj | hj
            · rw [dif_pos hi, dif_pos hj]
              rcases Decidable.em (i = j) with rfl | hne
              · rw [if_pos rfl, if_pos rfl]
              · rw [if_neg hne]; apply if_neg; intro he; exact hne (Fin.ext (by injection he))
            · rw [dif_pos hi, dif_neg hj, hX _ _ (Nat.zero_le _),
                  if_neg (fun (he : i = j) => hj (he ▸ hi))]
          · rcases Decidable.em (j.1 < m) with hj | hj
            · rw [dif_neg hi, dif_pos hj, if_neg (fun (he : i = j) => hi (he ▸ hj))]
            · rw [dif_neg hi, dif_neg hj]
              rcases Decidable.em (i = j) with rfl | hne
              · rw [if_pos rfl, if_pos rfl]
              · rw [if_neg hne]; apply if_neg; intro he
                have hv : i.1 - m = j.1 - m := by injection he
                exact hne (Fin.ext (by omega))
        rw [heq _ _ hid, gl_inv_id H φ hmul]
      | succ s ihs =>
        have hcol : ∀ (t : Nat), t ≤ k → ∀ (X : Fin m → Fin k → R.Carrier),
            (∀ (p : Fin m) (q : Fin k), s + 1 ≤ p.1 → X p q = R.zero) →
            (∀ (q : Fin k), t ≤ q.1 → X ⟨s, hs⟩ q = R.zero) →
            φ (glBlockUpper (glId R m) X (glId R k)) = H.zero := by
          intro t ht
          induction t with
          | zero =>
            intro X hX1 hX2
            apply ihs (Nat.le_of_succ_le hs) X
            intro p q hp
            rcases Decidable.em (p.1 = s) with rfl | hne
            · exact hX2 q (Nat.zero_le _)
            · exact hX1 p q (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hp (Ne.symm hne)))
          | succ t iht =>
            intro X hX1 hX2
            have hsm : s < m := hs
            let p0 : Fin (m + k) := ⟨s, Nat.lt_of_lt_of_le hs (Nat.le_add_right m k)⟩
            let q0 : Fin (m + k) := ⟨m + t, Nat.add_lt_add_left ht m⟩
            have hpq : p0 ≠ q0 := fun he => by
              have hv : s = m + t := congrArg Fin.val he
              omega
            let r := X ⟨s, hs⟩ ⟨t, ht⟩
            let X' : Fin m → Fin k → R.Carrier := fun p q =>
              if p.1 = s ∧ q.1 = t then R.zero else X p q
            let E := glElem p0 q0 hpq r
            have hmulE : IsGLMul (glBlockUpper (glId R m) X' (glId R k)) E
                (glBlockUpper (glId R m) X (glId R k)) := by
              funext i j
              dsimp [matMul, glBlockUpper, glElem, glId, matId]
              rcases Decidable.em (j = q0) with rfl | hjq
              · have hsplit : ∀ l : Fin (m + k),
                    R.mul ((glBlockUpper (glId R m) X' (glId R k)).val i l)
                          (if l = p0 ∧ q0 = q0 then r else if l = q0 then R.one else R.zero) =
                    R.add (if l = p0 then R.mul ((glBlockUpper (glId R m) X' (glId R k)).val i p0) r else R.zero)
                          (if l = q0 then R.mul ((glBlockUpper (glId R m) X' (glId R k)).val i q0) R.one else R.zero) := by
                  intro l
                  rcases Decidable.em (l = p0) with rfl | hlp
                  · rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_neg hpq, ring_add_zero]
                  · rcases Decidable.em (l = q0) with rfl | hlq
                    · rw [if_neg (fun h => hlp h.1), if_pos rfl, if_neg hlp, if_pos rfl, R.zero_add]
                    · rw [if_neg (fun h => hlp h.1), if_neg hlq, if_neg hlp, if_neg hlq,
                          ring_mul_zero, R.zero_add]
                change (glBlockUpper (glId R m) X (glId R k)).val i q0 =
                       finSum R.zero R.add fun l =>
                         R.mul ((glBlockUpper (glId R m) X' (glId R k)).val i l)
                               (if l = p0 ∧ q0 = q0 then r else if l = q0 then R.one else R.zero)
                rw [finSum_congr R.zero R.add hsplit,
                    finSum_add R.zero R.add R.add_assoc R.add_comm R.zero_add,
                    finSum_single R.zero R.add R.zero_add (ring_add_zero R) p0 _ (fun l hl => if_neg hl),
                    finSum_single R.zero R.add R.zero_add (ring_add_zero R) q0 _ (fun l hl => if_neg hl),
                    if_pos rfl, if_pos rfl, R.mul_one]
                dsimp [glBlockUpper, glId, matId, p0, q0, X', r]
                rcases Decidable.em (i.1 < m) with hi | hi
                · rw [dif_pos hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m t)),
                      dif_pos hi, dif_pos hsm, dif_pos hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m t))]
                  simp only [Nat.add_sub_cancel_left]
                  rcases Decidable.em (i.1 = s) with his | his
                  · have hieq : (⟨i.1, hi⟩ : Fin m) = ⟨s, hs⟩ := Fin.ext his
                    rw [if_pos hieq, R.one_mul, if_pos ⟨his, trivial⟩, ring_add_zero, hieq]
                  · have hine : (⟨i.1, hi⟩ : Fin m) ≠ ⟨s, hs⟩ := fun he => his (by injection he)
                    rw [if_neg hine, ring_zero_mul, R.zero_add, if_neg (fun h => his h.1)]
                · rw [dif_neg hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m t)),
                      dif_neg hi, dif_pos hsm, ring_zero_mul, R.zero_add,
                      dif_neg hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m t))]
              · change (glBlockUpper (glId R m) X (glId R k)).val i j =
                       finSum R.zero R.add fun l =>
                         R.mul ((glBlockUpper (glId R m) X' (glId R k)).val i l)
                               (if l = p0 ∧ j = q0 then r else if l = j then R.one else R.zero)
                rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) j _ (fun l hl => by
                  rw [if_neg (fun h => hjq h.2), if_neg hl, ring_mul_zero]),
                  if_neg (fun h => hjq h.2), if_pos rfl, R.mul_one]
                dsimp [glBlockUpper, X']
                rcases Decidable.em (i.1 < m) with hi | hi
                · rcases Decidable.em (j.1 < m) with hj | hj
                  · simp only [hi, hj, dite_true]
                  · simp only [hi, hj, dite_true, dite_false]
                    have hjt : j.1 - m ≠ t := fun hsub => hjq (Fin.ext (by dsimp [q0]; omega))
                    rw [if_neg (fun h => hjt h.2)]
                · simp only [hi, dite_false]
            rw [hmul _ _ _ hmulE, helem p0 q0 hpq r E (fun _ _ => rfl), ab_add_zero]
            apply iht (Nat.le_of_succ_le ht) X'
            · intro p q hp
              dsimp [X']; rw [if_neg (fun h => by omega)]; exact hX1 p q hp
            · intro q hq
              dsimp [X']
              rcases Decidable.em (q.1 = t) with hqt | hqt
              · rw [if_pos ⟨rfl, hqt⟩]
              · rw [if_neg (fun h => hqt h.2)]
                exact hX2 q (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hq (Ne.symm hqt)))
        exact fun X hX1 => hcol k (Nat.le_refl k) X hX1 (fun q hq => False.elim (Nat.not_lt.mpr hq q.2))
    exact fun X => hrow m (Nat.le_refl m) X (fun p _ hp => False.elim (Nat.not_lt.mpr hp p.2))
  -- Step 2: Factor M = diag(A, C) * [[I_m, A⁻¹ B], [0, I_k]]
  let X : Fin m → Fin k → R.Carrier := fun p q =>
    finSum R.zero R.add fun r : Fin m => R.mul (A.inv p r) (B r q)
  let U := glBlockUpper (glId R m) X (glId R k)
  let D := glBlockUpper A (fun _ _ => R.zero) C
  have hfac : IsGLMul D U M := by
    funext i j
    rw [hM i j]
    dsimp [matMul, D, U, glBlockUpper, glId, matId, X]
    rw [finSum_split R.zero R.add R.add_assoc (ring_add_zero R) m k]
    rcases Decidable.em (i.1 < m) with hi | hi
    · rw [finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun l : Fin k => by
        dsimp; rw [dif_pos hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m l.1)), ring_zero_mul]),
        ring_add_zero]
      rcases Decidable.em (j.1 < m) with hj | hj
      · rw [dif_pos hi, dif_pos hj]
        rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) ⟨j.1, hj⟩ _ (fun l hl => by
          simp only [hi, hj, l.2, dite_true, hl, ite_false, ring_mul_zero])]
        simp only [hi, hj, dite_true, ite_true, R.mul_one]
      · rw [dif_pos hi, dif_neg hj]
        let j' : Fin k := ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
        rw [finSum_congr R.zero R.add
          (g := fun l : Fin m => finSum R.zero R.add fun r : Fin m =>
            R.mul (R.mul (A.val ⟨i.1, hi⟩ l) (A.inv l r)) (B r j'))
          (fun l => by
            dsimp [j']; simp only [hi, hj, l.2, dite_true, ite_true, dite_false]
            rw [finSum_map R.zero R.add R.zero R.add (R.mul (A.val ⟨i.1, hi⟩ l))
                  (ring_mul_zero R _) (fun x y => R.left_distrib _ x y)]
            exact finSum_congr R.zero R.add fun r => (R.mul_assoc _ _ _).symm)]
        rw [finSum_swap R.zero R.add R.add_assoc R.add_comm R.zero_add]
        rw [finSum_congr R.zero R.add (g := fun r : Fin m => R.mul (matId R m ⟨i.1, hi⟩ r) (B r j'))
          (fun r => by
            rw [← A.mul_inv]
            exact (finSum_map R.zero R.add R.zero R.add (fun x => R.mul x (B r j'))
              (ring_zero_mul R _) (fun x y => R.right_distrib x y _) _).symm)]
        rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) ⟨i.1, hi⟩ _ (fun r hr => by
          dsimp [matId]; rw [if_neg hr.symm, ring_zero_mul])]
        dsimp [matId, j']; rw [if_pos rfl, R.one_mul]
    · rw [finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun l : Fin m => by
        dsimp; rw [dif_neg hi, dif_pos l.2, ring_zero_mul]), R.zero_add]
      rcases Decidable.em (j.1 < m) with hj | hj
      · rw [dif_neg hi, dif_pos hj]
        exact (finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun l : Fin k => by
          dsimp; rw [dif_neg (Nat.not_lt.mpr (Nat.le_add_right m l.1)), dif_pos hj, ring_mul_zero])).symm
      · rw [dif_neg hi, dif_neg hj]
        let i' : Fin k := ⟨i.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
        let j' : Fin k := ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
        rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) j' _ (fun l hl => by
          dsimp [j']
          rw [dif_neg (Nat.not_lt.mpr (Nat.le_add_right m l.1)), dif_neg hj]
          have hsub : (⟨m + l.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt (Nat.not_lt.mpr (Nat.le_add_right m l.1))) (Nat.add_lt_add_left l.2 m)⟩ : Fin k) = l :=
            Fin.ext (Nat.add_sub_cancel_left m l.1)
          rw [hsub, if_neg hl, ring_mul_zero])]
        dsimp [i', j']
        rw [dif_neg hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j'.1)),
            dif_neg (Nat.not_lt.mpr (Nat.le_add_right m j'.1)), dif_neg hj]
        have hsub : (⟨m + j'.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt (Nat.not_lt.mpr (Nat.le_add_right m j'.1))) (Nat.add_lt_add_left j'.2 m)⟩ : Fin k) = j' :=
          Fin.ext (Nat.add_sub_cancel_left m j'.1)
        rw [hsub, if_pos rfl, R.mul_one]
  -- Step 3: Factor D = diag(A, I_k) * diag(I_m, C)
  let DA := glBlockUpper A (fun _ _ => R.zero) (glId R k)
  let DC := glBlockUpper (glId R m) (fun _ _ => R.zero) C
  have hfacD : IsGLMul DA DC D := by
    funext i j
    dsimp [matMul, DA, DC, D, glBlockUpper, glId, matId]
    rw [finSum_split R.zero R.add R.add_assoc (ring_add_zero R) m k]
    rcases Decidable.em (i.1 < m) with hi | hi
    · rw [finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun l : Fin k => by
        dsimp; rw [dif_pos hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m l.1)), ring_zero_mul]),
        ring_add_zero]
      rcases Decidable.em (j.1 < m) with hj | hj
      · rw [dif_pos hi, dif_pos hj]
        rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) ⟨j.1, hj⟩ _ (fun l hl => by
          simp only [hi, hj, l.2, dite_true, hl, ite_false, ring_mul_zero])]
        simp only [hi, hj, dite_true, ite_true, R.mul_one]
      · rw [dif_pos hi, dif_neg hj]
        exact (finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun l : Fin m => by
          dsimp; rw [dif_pos l.2, dif_neg hj, ring_mul_zero])).symm
    · rw [finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun l : Fin m => by
        dsimp; rw [dif_neg hi, dif_pos l.2, ring_zero_mul]), R.zero_add]
      rcases Decidable.em (j.1 < m) with hj | hj
      · rw [dif_neg hi, dif_pos hj]
        exact (finSum_zero R.zero R.add (R.zero_add R.zero) _ (fun l : Fin k => by
          dsimp; rw [dif_neg (Nat.not_lt.mpr (Nat.le_add_right m l.1)), dif_pos hj, ring_mul_zero])).symm
      · rw [dif_neg hi, dif_neg hj]
        let i' : Fin k := ⟨i.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
        let j' : Fin k := ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
        rw [finSum_single R.zero R.add R.zero_add (ring_add_zero R) i' _ (fun l hl => by
          dsimp [i']
          rw [dif_neg hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m l.1))]
          have hsub : (⟨m + l.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt (Nat.not_lt.mpr (Nat.le_add_right m l.1))) (Nat.add_lt_add_left l.2 m)⟩ : Fin k) = l :=
            Fin.ext (Nat.add_sub_cancel_left m l.1)
          rw [hsub, if_neg hl.symm, ring_zero_mul])]
        dsimp [i', j']
        rw [dif_neg hi, dif_neg (Nat.not_lt.mpr (Nat.le_add_right m i'.1)),
            dif_neg (Nat.not_lt.mpr (Nat.le_add_right m i'.1)), dif_neg hj]
        have hsub : (⟨m + i'.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt (Nat.not_lt.mpr (Nat.le_add_right m i'.1))) (Nat.add_lt_add_left i'.2 m)⟩ : Fin k) = i' :=
          Fin.ext (Nat.add_sub_cancel_left m i'.1)
        rw [hsub, if_pos rfl, R.one_mul]
  -- Step 4: Iterated stabilization φ(diag(A, I_k)) = φ(A)
  have hdiag_right : ∀ {a b : Nat} (Z : GLMatrix R a),
      φ (glBlockUpper Z (fun _ _ => R.zero) (glId R b)) = φ Z := by
    intro a b Z
    induction b with
    | zero =>
      apply heq
      funext i j
      dsimp [glBlockUpper]
      have hi : i.1 < a := i.2
      have hj : j.1 < a := j.2
      simp only [hi, hj, dite_true, ite_true]
    | succ b ih =>
      have hst : IsGLStab (glBlockUpper (m := a) (k := b) Z (fun _ _ => R.zero) (glId R b))
          (glBlockUpper (m := a) (k := b + 1) Z (fun _ _ => R.zero) (glId R (b + 1))) := by
        intro i j
        dsimp [glBlockUpper, glId, matId]
        rcases Decidable.em (i.1 < a + b) with hiab | hiab
        · rcases Decidable.em (j.1 < a + b) with hjab | hjab
          · rcases Decidable.em (i.1 < a) with hia | hia
            · rcases Decidable.em (j.1 < a) with hja | hja
              · simp only [hiab, hjab, hia, hja, dite_true]
              · simp only [hiab, hjab, hia, hja, dite_true, dite_false]
            · rcases Decidable.em (j.1 < a) with hja | hja
              · simp only [hiab, hjab, hia, hja, dite_true, dite_false]
              · simp only [hiab, hjab, hia, hja, dite_true, dite_false]
                rcases Decidable.em (i.1 - a = j.1 - a) with he | hne
                · rw [if_pos (Fin.ext he), if_pos (Fin.ext he)]
                · rw [if_neg (fun h => hne (by injection h)), if_neg (fun h => hne (by injection h))]
          · have hja : ¬ j.1 < a := by omega
            rcases Decidable.em (i.1 < a) with hia | hia
            · simp only [hiab, hjab, hia, hja, dite_true, dite_false]
            · simp only [hiab, hjab, hia, hja, dite_true, dite_false]
              apply if_neg; intro he; have hv : i.1 - a = j.1 - a := by injection he
              omega
        · have hia : ¬ i.1 < a := by omega
          rcases Decidable.em (j.1 < a + b) with hjab | hjab
          · rcases Decidable.em (j.1 < a) with hja | hja
            · simp only [hiab, hjab, hia, hja, dite_true, dite_false, ite_true]
            · simp only [hiab, hjab, hia, hja, dite_false, ite_true]
              apply if_neg; intro he; have hv : i.1 - a = j.1 - a := by injection he
              omega
          · have hja : ¬ j.1 < a := by omega
            simp only [hiab, hjab, hia, hja, dite_false, ite_false]
            apply if_pos; exact Fin.ext (by dsimp only; omega)
      rw [hstab _ _ hst, ih]
  -- Step 5: Swap diag(I_m, C) to diag(C, I_m) by blockSwap permutation matrix
  have hDC_eq : φ DC = φ C := by
    let P := glPerm R (blockSwap m k)
    let DC' := glCast (Nat.add_comm k m) (glBlockUpper C (fun _ _ => R.zero) (glId R m))
    have hconj_val : (glMul (glMul P DC') (glInv P)).val = DC.val := by
      funext i j
      rw [glPerm_conj (blockSwap m k) DC' i j]
      rw [glCast_val (Nat.add_comm k m)]
      dsimp [blockSwap, DC, glBlockUpper, glId, matId]
      rcases Decidable.em (i.1 < m) with hi | hi
      · rcases Decidable.em (j.1 < m) with hj | hj
        · have h1 : ¬ k + i.1 < k := by omega
          have h2 : ¬ k + j.1 < k := by omega
          simp only [hi, hj, h1, h2, dite_true, dite_false]
          rcases Decidable.em (i.1 = j.1) with hij | hij
          · have hfe : (⟨i.1, hi⟩ : Fin m) = ⟨j.1, hj⟩ := Fin.ext hij
            rw [if_pos (Fin.ext (by dsimp only; omega)), if_pos hfe]
          · rw [if_neg (fun he => hij (by have hv : k + i.1 - k = k + j.1 - k := (by injection he); omega)),
                if_neg (fun he => hij (by injection he))]
        · have h1 : ¬ k + i.1 < k := by omega
          have h2 : j.1 - m < k := by omega
          simp only [hi, hj, h1, h2, dite_true, dite_false]
      · rcases Decidable.em (j.1 < m) with hj | hj
        · have h1 : i.1 - m < k := by omega
          have h2 : ¬ k + j.1 < k := by omega
          simp only [hi, hj, h1, h2, dite_true, dite_false]
        · have h1 : i.1 - m < k := by omega
          have h2 : j.1 - m < k := by omega
          simp only [hi, hj, h1, h2, dite_true, dite_false]
    rw [← heq _ _ hconj_val, gl_inv_conj H φ hmul P DC',
        gl_inv_cast H φ (Nat.add_comm k m), hdiag_right C]
  rw [hmul _ _ _ hfac, hunip X, ab_add_zero, hmul _ _ _ hfacD, hdiag_right A, hDC_eq]

/-- Any `IsAdditiveK1`-compatible invariant satisfies Whitehead's stabilization and elementary laws. -/
private theorem gl_usual_of_additive {R : Ring} (H : AbGroup)
    (φ : ∀ {n}, GLMatrix R n → H.Carrier)
    (_heq : ∀ {n} (A B : GLMatrix R n), A.val = B.val → φ A = φ B)
    (hmul : ∀ {n} (A B C : GLMatrix R n), IsGLMul A B C → φ C = H.add (φ A) (φ B))
    (hbu : ∀ {m k} (A : GLMatrix R m) (B : Fin m → Fin k → R.Carrier)
      (C : GLMatrix R k) (M : GLMatrix R (m + k)),
      IsBlockUpper A B C M → φ M = H.add (φ A) (φ C)) :
    (∀ {n} (A : GLMatrix R n) (B : GLMatrix R (n + 1)), IsGLStab A B → φ B = φ A) ∧
    (∀ {n} (p q : Fin n) (hne : p ≠ q) (r : R.Carrier) (E : GLMatrix R n),
      IsElemMat p q hne r E → φ E = H.zero) := by
  constructor
  · intro n A B hst
    have hbuB : IsBlockUpper A (fun _ _ => R.zero) (glId R 1) B := by
      intro i j
      rw [hst i j]
      dsimp [glId, matId]
      rcases Decidable.em (i.1 < n) with hi | hi
      · rcases Decidable.em (j.1 < n) with hj | hj
        · simp only [hi, hj, dite_true]
        · simp only [hi, hj, dite_true, dite_false]
      · rcases Decidable.em (j.1 < n) with hj | hj
        · simp only [hi, hj, dite_true, dite_false, ite_true]
        · simp only [hi, hj, dite_false, ite_false]
          have hi0 : (⟨i.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩ : Fin 1) =
                     ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩ :=
            Fin.ext (by omega)
          rw [if_pos hi0]
    rw [hbu A _ (glId R 1) B hbuB, gl_inv_id H φ hmul 1, ab_add_zero]
  · intro n p q hne r E hE
    have hn2 : 2 ≤ n := by
      rcases n with _ | _ | k
      · exact Fin.elim0 p
      · exact False.elim (hne (Fin.ext (by omega)))
      · omega
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let σ₁ : Equiv (Fin n) (Fin n) := swapFin i0 p
    let q' : Fin n := σ₁.symm q
    have hq'0 : q' ≠ i0 := fun he => by
      have hq : q = p := by
        calc q = σ₁ (σ₁.symm q) := (σ₁.apply_symm_apply q).symm
          _ = σ₁ i0 := congrArg σ₁ he
          _ = p := by dsimp [σ₁, swapFin]
      exact hne hq.symm
    let σ₂ : Equiv (Fin n) (Fin n) := swapFin i1 q'
    let σ : Equiv (Fin n) (Fin n) := σ₂.trans σ₁
    have hσ0 : σ i0 = p := by
      change σ₁ (σ₂ i0) = p
      have h01 : i0 ≠ i1 := fun he => by have hv : (0 : Nat) = 1 := congrArg Fin.val he; omega
      have h20 : σ₂ i0 = i0 := by
        dsimp [σ₂, swapFin]; rw [if_neg h01, if_neg hq'0.symm]
      rw [h20]; dsimp [σ₁, swapFin]
    have hσ1 : σ i1 = q := by
      change σ₁ (σ₂ i1) = q
      have h21 : σ₂ i1 = q' := by dsimp [σ₂, swapFin]
      rw [h21]; exact σ₁.apply_symm_apply q
    let P := glPerm R σ
    let E' := glMul (glMul P E) (glInv P)
    have hnsplit : 1 + (n - 1) = n := by omega
    let Ec := glCast hnsplit.symm E'
    let B : Fin 1 → Fin (n - 1) → R.Carrier := fun _ j => if j.1 = 0 then r else R.zero
    have hbuEc : IsBlockUpper (glId R 1) B (glId R (n - 1)) Ec := by
      intro i j
      rw [glCast_val hnsplit.symm, glPerm_conj σ E, hE]
      have hσ_eq_p : ∀ x : Fin n, σ x = p ↔ x = i0 := fun x =>
        ⟨fun h => σ.injective (h.trans hσ0.symm), fun h => h ▸ hσ0⟩
      have hσ_eq_q : ∀ x : Fin n, σ x = q ↔ x = i1 := fun x =>
        ⟨fun h => σ.injective (h.trans hσ1.symm), fun h => h ▸ hσ1⟩
      have hσ_eq : ∀ x y : Fin n, σ x = σ y ↔ x = y := fun x y =>
        ⟨fun h => σ.injective h, fun h => h ▸ rfl⟩
      dsimp [glId, matId, B]
      rcases Decidable.em (i.1 < 1) with hi | hi
      · rcases Decidable.em (j.1 < 1) with hj | hj
        · rw [dif_pos hi, dif_pos hj]
          have hi0 : (⟨i.1, by omega⟩ : Fin n) = i0 := Fin.ext (by dsimp [i0]; omega)
          have hj0 : (⟨j.1, by omega⟩ : Fin n) = i0 := Fin.ext (by dsimp [i0]; omega)
          have h01 : i0 ≠ i1 := fun he => by have hv : (0 : Nat) = 1 := congrArg Fin.val he; omega
          rw [if_neg (fun h => h01 (hj0 ▸ (hσ_eq_q _).mp h.2)),
              if_pos ((hσ_eq _ _).mpr (hi0.trans hj0.symm)),
              if_pos (Fin.ext (by omega))]
        · rw [dif_pos hi, dif_neg hj]
          have hi0 : (⟨i.1, by omega⟩ : Fin n) = i0 := Fin.ext (by dsimp [i0]; omega)
          rcases Decidable.em (j.1 - 1 = 0) with hj1 | hj1
          · have hj1' : (⟨j.1, by omega⟩ : Fin n) = i1 := Fin.ext (by dsimp [i1]; omega)
            rw [if_pos ⟨(hσ_eq_p _).mpr hi0, (hσ_eq_q _).mpr hj1'⟩, if_pos hj1]
          · have hjn1 : (⟨j.1, by omega⟩ : Fin n) ≠ i1 := fun he => hj1 (by have hv : j.1 = 1 := congrArg Fin.val he; omega)
            have hijn : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := fun he => hj (by have hv : i.1 = j.1 := (by injection he); omega)
            rw [if_neg (fun h => hjn1 ((hσ_eq_q _).mp h.2)),
                if_neg (fun h => hijn ((hσ_eq _ _).mp h)), if_neg hj1]
      · rcases Decidable.em (j.1 < 1) with hj | hj
        · rw [dif_neg hi, dif_pos hj]
          have hin0 : (⟨i.1, by omega⟩ : Fin n) ≠ i0 := fun he => hi (by have hv : i.1 = 0 := congrArg Fin.val he; omega)
          have hijn : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := fun he => hi (by have hv : i.1 = j.1 := (by injection he); omega)
          rw [if_neg (fun h => hin0 ((hσ_eq_p _).mp h.1)),
              if_neg (fun h => hijn ((hσ_eq _ _).mp h))]
        · rw [dif_neg hi, dif_neg hj]
          have hin0 : (⟨i.1, by omega⟩ : Fin n) ≠ i0 := fun he => hi (by have hv : i.1 = 0 := congrArg Fin.val he; omega)
          rw [if_neg (fun h => hin0 ((hσ_eq_p _).mp h.1))]
          rcases Decidable.em (i.1 = j.1) with hij | hij
          · rw [if_pos ((hσ_eq _ _).mpr (Fin.ext hij)), if_pos (Fin.ext (by dsimp only; omega))]
          · rw [if_neg (fun h => hij (by have he := (hσ_eq _ _).mp h; injection he)),
                if_neg (fun he => hij (by have hv : i.1 - 1 = j.1 - 1 := (by injection he); omega))]
    have hE_eq : φ E = φ Ec := by
      rw [← gl_inv_conj H φ hmul P E, ← gl_inv_cast H φ hnsplit.symm E']
    rw [hE_eq, hbu (glId R 1) B (glId R (n - 1)) Ec hbuEc,
        gl_inv_id H φ hmul 1, gl_inv_id H φ hmul (n - 1), H.zero_add]

private theorem k1_isAdditive (R : Ring) : IsAdditiveK1 R (K1Group R) (@k1Cls R) where
  cls_eq := (k1_isUsual R).cls_eq
  cls_mul := (k1_isUsual R).cls_mul
  cls_block_upper A B C M hM :=
    gl_block_upper_of_usual (K1Group R) (@k1Cls R)
      (k1_isUsual R).cls_eq (k1_isUsual R).cls_mul (k1_isUsual R).cls_stab (k1_isUsual R).cls_elem
      A B C M hM
  univ_exists H φ heq hmul hbu := by
    have h := gl_usual_of_additive H φ heq hmul hbu
    exact (k1_isUsual R).univ_exists H φ heq hmul h.1 h.2
  univ_unique := (k1_isUsual R).univ_unique

private theorem clause2_k1_recovery (R : Ring) :
    (∃ (G : AbGroup) (cls : ∀ {n}, GLMatrix R n → G.Carrier),
      IsUsualK1 R G cls ∧ IsAdditiveK1 R G cls) ∧
    (∀ (G₁ G₂ : AbGroup)
       (cls₁ : ∀ {n}, GLMatrix R n → G₁.Carrier)
       (cls₂ : ∀ {n}, GLMatrix R n → G₂.Carrier),
      IsUsualK1 R G₁ cls₁ → IsAdditiveK1 R G₂ cls₂ →
      ∃ iso : AbIso G₁ G₂, ∀ {n} (A : GLMatrix R n), iso.fwd.toFun (cls₁ A) = cls₂ A) := by
  refine ⟨⟨K1Group R, @k1Cls R, k1_isUsual R, k1_isAdditive R⟩, ?_⟩
  intro G₁ G₂ cls₁ cls₂ h₁ h₂
  have h₂_usual := gl_usual_of_additive G₂ cls₂ h₂.cls_eq h₂.cls_mul h₂.cls_block_upper
  have h₁_bu : ∀ {m k} (A : GLMatrix R m) (B : Fin m → Fin k → R.Carrier)
      (C : GLMatrix R k) (M : GLMatrix R (m + k)),
      IsBlockUpper A B C M → cls₁ M = G₁.add (cls₁ A) (cls₁ C) :=
    fun A B C M hM => gl_block_upper_of_usual G₁ cls₁ h₁.cls_eq h₁.cls_mul h₁.cls_stab h₁.cls_elem A B C M hM
  rcases h₁.univ_exists G₂ cls₂ h₂.cls_eq h₂.cls_mul h₂_usual.1 h₂_usual.2 with ⟨fwd, hfwd⟩
  rcases h₂.univ_exists G₁ cls₁ h₁.cls_eq h₁.cls_mul h₁_bu with ⟨bwd, hbwd⟩
  refine ⟨{
    fwd := fwd
    bwd := bwd
    bwd_fwd := h₁.univ_unique G₁ (abHomComp bwd fwd)
      { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      (fun A => by dsimp [abHomComp]; rw [hfwd, hbwd])
    fwd_bwd := h₂.univ_unique G₂ (abHomComp fwd bwd)
      { toFun := id, map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      (fun A => by dsimp [abHomComp]; rw [hbwd, hfwd])
  }, hfwd⟩

/-! ## Section 3: Non-Degenerate Positive Witnesses (Clause 3) -/

/-! ### Clause 3a: `U(PointWald) ≅ ℤ` sending `u₀ ↦ 1` -/

private def pointWald_isUsualK0 : IsUsualK0 PointWald IntAbGroup where
  cls := fun | false => (0 : Int) | true => (1 : Int)
  cls_zero := rfl
  cls_weq {X Y} f hf := by
    cases X <;> cases Y
    · rfl
    · exact False.elim hf
    · exact False.elim hf
    · rfl
  cls_cof s := by
    cases s <;> rfl
  univ_exists H φ hzero _ _ := by
    refine ⟨{
      toFun := zsmul H (φ true)
      map_zero := rfl
      map_add := zsmul_add H (φ true)
      map_neg := zsmul_neg H (φ true)
    }, ?_⟩
    intro X
    cases X with
    | false => exact hzero.symm
    | true =>
      change H.add H.zero (φ true) = φ true
      exact H.zero_add (φ true)
  univ_unique H ψ₁ ψ₂ hgen x := by
    have h1 : ψ₁.toFun (Int.ofNat 1) = ψ₂.toFun (Int.ofNat 1) := hgen true
    have hnat : ∀ n : Nat, ψ₁.toFun (Int.ofNat n) = ψ₂.toFun (Int.ofNat n) := by
      intro n
      induction n with
      | zero => exact ψ₁.map_zero.trans ψ₂.map_zero.symm
      | succ n ih =>
        exact (ψ₁.map_add (Int.ofNat n) (Int.ofNat 1)).trans
          ((congrArg₂ H.add ih h1).trans (ψ₂.map_add (Int.ofNat n) (Int.ofNat 1)).symm)
    cases x with
    | ofNat n => exact hnat n
    | negSucc n =>
      exact (ψ₁.map_neg (Int.ofNat (n + 1))).trans
        ((congrArg H.neg (hnat (n + 1))).trans (ψ₂.map_neg (Int.ofNat (n + 1))).symm)

private def evalObj_pointWald_true_weq :
    ExactNatWeq (evalObj PointWald true) (ExactFunctor.id PointWald) where
  app := fun | false => PUnit.unit | true => true
  isWeq := fun | false => trivial | true => trivial
  naturality {X Y} f := by
    cases X <;> cases Y
    · rfl
    · rfl
    · rfl
    · cases f <;> rfl

private theorem clause3a_pointWald_k0 (U : AdditiveInvariant) (u₀ : (U.val PointWald).Carrier)
    (hU : IsUniversalAdditiveInvariant U u₀) :
    ∃ iso : AbIso (U.val PointWald) IntAbGroup, iso.fwd.toFun u₀ = (1 : Int) := by
  rcases clause1_universal_k0.2.2 U u₀ hU PointWald IntAbGroup pointWald_isUsualK0 with ⟨iso, hiso⟩
  refine ⟨iso, ?_⟩
  have hev : (U.map (evalObj PointWald true)).toFun u₀ = u₀ := by
    rw [U.map_weq evalObj_pointWald_true_weq u₀, U.map_id]
  have h1 := hiso true
  rw [hev] at h1
  exact h1

/-! ### Clause 3b: `K_1(𝔽₃) ≠ 0` via Constructive Determinant over `𝔽₃` -/

private def f3DecEq : DecidableEq F3
  | .z0, .z0 => isTrue rfl
  | .z0, .z1 => isFalse (fun h => by cases h)
  | .z0, .z2 => isFalse (fun h => by cases h)
  | .z1, .z0 => isFalse (fun h => by cases h)
  | .z1, .z1 => isTrue rfl
  | .z1, .z2 => isFalse (fun h => by cases h)
  | .z2, .z0 => isFalse (fun h => by cases h)
  | .z2, .z1 => isFalse (fun h => by cases h)
  | .z2, .z2 => isTrue rfl

private theorem f3Add_zero (a : F3) : f3Add a .z0 = a := by cases a <;> rfl
private theorem f3Zero_add (a : F3) : f3Add .z0 a = a := by cases a <;> rfl
private theorem f3Add_comm (a b : F3) : f3Add a b = f3Add b a := by cases a <;> cases b <;> rfl
private theorem f3Add_assoc (a b c : F3) : f3Add (f3Add a b) c = f3Add a (f3Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem f3Add_neg (a : F3) : f3Add a (f3Neg a) = .z0 := by cases a <;> rfl
private theorem f3Mul_comm (a b : F3) : f3Mul a b = f3Mul b a := by cases a <;> cases b <;> rfl
private theorem f3Mul_assoc (a b c : F3) : f3Mul (f3Mul a b) c = f3Mul a (f3Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem f3Mul_zero (a : F3) : f3Mul a .z0 = .z0 := by cases a <;> rfl
private theorem f3Zero_mul (a : F3) : f3Mul .z0 a = .z0 := by cases a <;> rfl
private theorem f3One_mul (a : F3) : f3Mul .z1 a = a := by cases a <;> rfl
private theorem f3Mul_one (a : F3) : f3Mul a .z1 = a := by cases a <;> rfl
private theorem f3Left_distrib (a b c : F3) : f3Mul a (f3Add b c) = f3Add (f3Mul a b) (f3Mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem f3Right_distrib (a b c : F3) : f3Mul (f3Add a b) c = f3Add (f3Mul a c) (f3Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem f3Mul_neg_left (a b : F3) : f3Mul (f3Neg a) b = f3Neg (f3Mul a b) := by
  cases a <;> cases b <;> rfl
private theorem f3Mul_neg_right (a b : F3) : f3Mul a (f3Neg b) = f3Neg (f3Mul a b) := by
  cases a <;> cases b <;> rfl
private theorem f3Neg_add (a b : F3) : f3Neg (f3Add a b) = f3Add (f3Neg a) (f3Neg b) := by
  cases a <;> cases b <;> rfl
private theorem f3Neg_eq_zero {a : F3} (h : f3Neg a = .z0) : a = .z0 := by
  cases a <;> first | rfl | cases h
private theorem f3Add_self_eq_zero {a : F3} (h : f3Add a a = .z0) : a = .z0 := by
  cases a <;> first | rfl | cases h
private theorem f3Mul_self_of_ne_zero {a : F3} (ha : a ≠ .z0) : f3Mul a a = .z1 := by
  cases a with
  | z0 => exact False.elim (ha rfl)
  | z1 => rfl
  | z2 => rfl

private def f3Sign (k : Nat) : F3 :=
  if k % 2 = 0 then .z1 else .z2

private theorem f3Sign_succ (k : Nat) : f3Sign (k + 1) = f3Neg (f3Sign k) := by
  dsimp [f3Sign]
  rcases Decidable.em (k % 2 = 0) with h | h
  · have h1 : ¬ (k + 1) % 2 = 0 := by omega
    rw [if_pos h, if_neg h1]; rfl
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]; rfl

private def skipIdx {n : Nat} (j : Fin (n + 1)) (c : Fin n) : Fin (n + 1) :=
  if c.1 < j.1 then ⟨c.1, Nat.lt_succ_of_lt c.2⟩
  else ⟨c.1 + 1, Nat.add_lt_add_right c.2 1⟩

private theorem finSum_skip {α : Type} (z : α) (add : α → α → α)
    (hza : ∀ a, add z a = a) (haz : ∀ a, add a z = a)
    {n : Nat} (p : Fin (n + 1)) (g : Fin (n + 1) → α) (hp : g p = z) :
    finSum z add g = finSum z add (fun k : Fin n => g (skipIdx p k)) := by
  induction n with
  | zero =>
    dsimp [finSum]
    have hp0 : (0 : Fin 1) = p := Fin.ext (Nat.lt_one_iff.mp p.2).symm
    rw [hp0, hp, hza]
  | succ n ih =>
    rcases Decidable.em (p.1 = n + 1) with hpeq | hpne
    · have hpf : p = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hpeq
      change add (finSum z add (fun i : Fin (n + 1) => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                 (g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
             finSum z add (fun k : Fin (n + 1) => g (skipIdx p k))
      rw [← hpf, hp, haz]
      apply finSum_congr
      intro k
      congr 1
      dsimp [skipIdx]
      have hk : k.1 < p.1 := by omega
      rw [if_pos hk]
    · have hplt : p.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.2) hpne
      let p' : Fin (n + 1) := ⟨p.1, hplt⟩
      have hp' : g ⟨p'.1, Nat.lt_succ_of_lt p'.2⟩ = z := hp
      change add (finSum z add (fun i : Fin (n + 1) => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                 (g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
             add (finSum z add (fun k : Fin n => g (skipIdx p ⟨k.1, Nat.lt_succ_of_lt k.2⟩)))
                 (g (skipIdx p ⟨n, Nat.lt_succ_self n⟩))
      rw [ih p' (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) hp']
      have hlast : skipIdx p ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
        dsimp [skipIdx]
        have hnot : ¬ n < p.1 := by omega
        rw [if_neg hnot]
      rw [hlast]
      congr 1
      apply finSum_congr
      intro k
      congr 1
      dsimp [skipIdx, p']
      rcases Decidable.em (k.1 < p.1) with hk | hk
      · simp only [hk, ite_true]
      · simp only [hk, ite_false]

private abbrev F3Mat (n : Nat) : Type := Fin n → Fin n → F3

private def f3MatMul {n : Nat} (A B : F3Mat n) : F3Mat n :=
  fun i k => finSum .z0 f3Add (fun j => f3Mul (A i j) (B j k))

private def f3MatId (n : Nat) : F3Mat n :=
  fun i j => if i = j then .z1 else .z0

private def minor0 {n : Nat} (j : Fin (n + 1)) (A : F3Mat (n + 1)) : F3Mat n :=
  fun r c => A ⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ (skipIdx j c)

private def f3Det : {n : Nat} → F3Mat n → F3
  | 0, _ => .z1
  | n + 1, A =>
      finSum .z0 f3Add fun j : Fin (n + 1) =>
        f3Mul (f3Sign j.1) (f3Mul (A ⟨0, Nat.zero_lt_succ n⟩ j) (f3Det (minor0 j A)))

private def setRow {n : Nat} (A : F3Mat n) (r : Fin n) (v : Fin n → F3) : F3Mat n :=
  fun i j => if i = r then v j else A i j

private theorem minor0_setRow_zero {n : Nat} (j : Fin (n + 1)) (A : F3Mat (n + 1))
    (v : Fin (n + 1) → F3) :
    minor0 j (setRow A ⟨0, Nat.zero_lt_succ n⟩ v) = minor0 j A := by
  funext r c
  dsimp [minor0, setRow]

private theorem minor0_setRow_succ {n : Nat} (j : Fin (n + 1)) (A : F3Mat (n + 1))
    (r : Fin n) (v : Fin (n + 1) → F3) :
    minor0 j (setRow A ⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ v) =
    setRow (minor0 j A) r (fun c => v (skipIdx j c)) := by
  funext i c
  dsimp [minor0, setRow]
  rcases Decidable.em (i = r) with rfl | hne
  · rw [if_pos rfl, if_pos rfl]
  · have hne' : (⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ : Fin (n + 1)) ≠
        ⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ :=
      fun h => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    rw [if_neg hne', if_neg hne]

private theorem f3Det_add_row {n : Nat} (A : F3Mat n) (r : Fin n) (u v : Fin n → F3) :
    f3Det (setRow A r (fun j => f3Add (u j) (v j))) =
    f3Add (f3Det (setRow A r u)) (f3Det (setRow A r v)) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    dsimp [f3Det]
    rcases Decidable.em (r.1 = 0) with hr0 | hr0
    · have hreq : r = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hr0
      subst hreq
      rw [← finSum_add .z0 f3Add f3Add_assoc f3Add_comm f3Zero_add]
      apply finSum_congr
      intro j
      rw [minor0_setRow_zero, minor0_setRow_zero, minor0_setRow_zero]
      dsimp [setRow]
      rw [f3Right_distrib, f3Left_distrib]
    · have hrpos : 0 < r.1 := Nat.pos_of_ne_zero hr0
      let r' : Fin n := ⟨r.1 - 1, Nat.sub_lt_left_of_lt_add hrpos (by omega)⟩
      have hreq : r = ⟨r'.1 + 1, Nat.add_lt_add_right r'.2 1⟩ := Fin.ext (by dsimp [r']; omega)
      rw [hreq, ← finSum_add .z0 f3Add f3Add_assoc f3Add_comm f3Zero_add]
      apply finSum_congr
      intro j
      rw [minor0_setRow_succ, minor0_setRow_succ, minor0_setRow_succ, ih]
      dsimp [setRow]
      rw [f3Left_distrib, f3Left_distrib]

private theorem f3Det_smul_row {n : Nat} (A : F3Mat n) (r : Fin n) (c : F3) (u : Fin n → F3) :
    f3Det (setRow A r (fun j => f3Mul c (u j))) = f3Mul c (f3Det (setRow A r u)) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    dsimp [f3Det]
    rw [finSum_map .z0 f3Add .z0 f3Add (f3Mul c) (f3Mul_zero c) (f3Left_distrib c)]
    apply finSum_congr
    intro j
    rcases Decidable.em (r.1 = 0) with hr0 | hr0
    · have hreq : r = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hr0
      subst hreq
      rw [minor0_setRow_zero, minor0_setRow_zero]
      dsimp [setRow]
      rw [← f3Mul_assoc, ← f3Mul_assoc, f3Mul_comm (f3Sign j.1) c, f3Mul_assoc, f3Mul_assoc]
    · have hrpos : 0 < r.1 := Nat.pos_of_ne_zero hr0
      let r' : Fin n := ⟨r.1 - 1, Nat.sub_lt_left_of_lt_add hrpos (by omega)⟩
      have hreq : r = ⟨r'.1 + 1, Nat.add_lt_add_right r'.2 1⟩ := Fin.ext (by dsimp [r']; omega)
      rw [hreq, minor0_setRow_succ, minor0_setRow_succ, ih]
      dsimp [setRow]
      rw [← f3Mul_assoc (A 0 j), f3Mul_comm (A 0 j) c, f3Mul_assoc c,
          ← f3Mul_assoc (f3Sign j.1), f3Mul_comm (f3Sign j.1) c, f3Mul_assoc c]

private theorem setRow_self {n : Nat} (A : F3Mat n) (r : Fin n) :
    setRow A r (fun j => A r j) = A := by
  funext i j
  dsimp [setRow]
  rcases Decidable.em (i = r) with rfl | hne
  · rw [if_pos rfl]
  · rw [if_neg hne]

private theorem f3Det_zero_row {n : Nat} (A : F3Mat n) (r : Fin n)
    (hz : ∀ j, A r j = .z0) : f3Det A = .z0 := by
  have hA : A = setRow A r (fun j => f3Mul .z0 (A r j)) := by
    funext i j
    dsimp [setRow]
    rcases Decidable.em (i = r) with rfl | hne
    · rw [if_pos rfl, f3Zero_mul, hz j]
    · rw [if_neg hne]
  rw [hA, f3Det_smul_row, f3Zero_mul]

private theorem skipIdx_comm {m : Nat} (p q : Fin (m + 2)) (hpq : p.1 < q.1) (c : Fin m) :
    skipIdx p (skipIdx ⟨q.1 - 1, by omega⟩ c) = skipIdx q (skipIdx ⟨p.1, by omega⟩ c) := by
  dsimp [skipIdx]
  rcases Decidable.em (c.1 < p.1) with hcp | hcp
  · have hcq : c.1 < q.1 - 1 := by omega
    rw [if_pos hcq, if_pos hcp]
    dsimp only
    rw [if_pos hcp, if_pos (by omega : c.1 < q.1)]
  · rw [if_neg hcp]
    rcases Decidable.em (c.1 < q.1 - 1) with hcq | hcq
    · rw [if_pos hcq]
      dsimp only
      rw [if_neg hcp, if_pos (by omega : c.1 + 1 < q.1)]
    · rw [if_neg hcq]
      dsimp only
      rw [if_neg (by omega : ¬ c.1 + 1 < p.1), if_neg (by omega : ¬ c.1 + 1 < q.1)]

private theorem f3Det_adj_eq {n : Nat} (A : F3Mat n) (r : Nat) (hr : r + 1 < n)
    (heq : ∀ j, A ⟨r, Nat.lt_of_succ_lt hr⟩ j = A ⟨r + 1, hr⟩ j) :
    f3Det A = .z0 := by
  induction n generalizing r with
  | zero => exact False.elim (by omega)
  | succ n ih =>
    cases r with
    | zero =>
      cases n with
      | zero => exact False.elim (by omega)
      | succ m =>
        dsimp [f3Det]
        let term : Fin (m + 2) → Fin (m + 1) → F3 := fun p k =>
          f3Mul (f3Sign p.1) (f3Mul (A (0 : Fin (m + 2)) p)
            (f3Mul (f3Sign k.1) (f3Mul (A ⟨1, by omega⟩ (skipIdx p k))
              (f3Det (minor0 k (minor0 p A))))))
        let T : Fin (m + 2) → Fin (m + 2) → F3 := fun p q =>
          if hlt : p.1 < q.1 then term p ⟨q.1 - 1, by omega⟩
          else if hgt : q.1 < p.1 then term p ⟨q.1, by omega⟩
          else .z0
        have hrow_eq : ∀ p : Fin (m + 2),
            f3Mul (f3Sign p.1) (f3Mul (A (0 : Fin (m + 2)) p) (f3Det (minor0 p A))) =
            finSum .z0 f3Add (fun q : Fin (m + 2) => T p q) := by
          intro p
          dsimp [f3Det]
          rw [finSum_map .z0 f3Add .z0 f3Add (f3Mul (A (0 : Fin (m + 2)) p))
                (f3Mul_zero _) (f3Left_distrib _),
              finSum_map .z0 f3Add .z0 f3Add (f3Mul (f3Sign p.1))
                (f3Mul_zero _) (f3Left_distrib _)]
          have hTp : T p p = .z0 := by
            dsimp [T]; rw [dif_neg (Nat.lt_irrefl _), dif_neg (Nat.lt_irrefl _)]
          rw [finSum_skip .z0 f3Add f3Zero_add f3Add_zero p (T p) hTp]
          apply finSum_congr
          intro k
          dsimp [T, term, minor0, skipIdx]
          rcases Decidable.em (k.1 < p.1) with hk | hk
          · rw [if_pos hk]; dsimp only
            rw [dif_neg (by omega : ¬ p.1 < k.1), dif_pos hk, if_pos hk]
          · rw [if_neg hk]; dsimp only
            rw [dif_pos (by omega : p.1 < k.1 + 1)]
            have hkn : ¬ k.1 + 1 - 1 < p.1 := by omega
            rw [if_neg hkn]
            simp only [Nat.add_sub_cancel]
        have hS_eq :
            finSum .z0 f3Add (fun j : Fin (m + 2) =>
              f3Mul (f3Sign j.1) (f3Mul (A (0 : Fin (m + 2)) j) (f3Det (minor0 j A)))) =
            finSum .z0 f3Add (fun p : Fin (m + 2) => finSum .z0 f3Add (fun q : Fin (m + 2) => T p q)) :=
          finSum_congr .z0 f3Add hrow_eq
        change finSum .z0 f3Add (fun j : Fin (m + 2) =>
              f3Mul (f3Sign j.1) (f3Mul (A (0 : Fin (m + 2)) j) (f3Det (minor0 j A)))) = .z0
        rw [hS_eq]
        have hanti : ∀ p q : Fin (m + 2), f3Add (T p q) (T q p) = .z0 := by
          intro p q
          have hpair : ∀ (a b : Fin (m + 2)) (hab : a.1 < b.1),
              f3Add (term a ⟨b.1 - 1, by omega⟩) (term b ⟨a.1, by omega⟩) = .z0 := by
            intro a b hab
            dsimp [term]
            have hsk1 : skipIdx a ⟨b.1 - 1, by omega⟩ = b := by
              dsimp [skipIdx]; rw [if_neg (by omega : ¬ b.1 - 1 < a.1)]; exact Fin.ext (by dsimp only; omega)
            have hsk2 : skipIdx b ⟨a.1, by omega⟩ = a := by
              dsimp [skipIdx]; rw [if_pos hab]
            have hmin : minor0 ⟨b.1 - 1, by omega⟩ (minor0 a A) = minor0 ⟨a.1, by omega⟩ (minor0 b A) := by
              funext r c
              dsimp [minor0]
              rw [skipIdx_comm a b hab c]
            have heq' : ∀ j, A (0 : Fin (m + 2)) j = A (1 : Fin (m + 2)) j := heq
            rw [hsk1, hsk2, hmin, ← heq' b, ← heq' a]
            have hsign : f3Mul (f3Sign a.1) (f3Sign (b.1 - 1)) = f3Neg (f3Mul (f3Sign b.1) (f3Sign a.1)) := by
              obtain ⟨k, hk⟩ : ∃ k, b.1 = k + 1 := ⟨b.1 - 1, by omega⟩
              rw [hk, Nat.add_sub_cancel, f3Sign_succ]
              cases f3Sign k <;> cases f3Sign a.1 <;> rfl
            have hcomm :
                f3Mul (f3Sign a.1) (f3Mul (A (0 : Fin (m + 2)) a)
                  (f3Mul (f3Sign (b.1 - 1)) (f3Mul (A (0 : Fin (m + 2)) b)
                    (f3Det (minor0 ⟨a.1, by omega⟩ (minor0 b A)))))) =
                f3Mul (f3Mul (f3Sign a.1) (f3Sign (b.1 - 1)))
                  (f3Mul (A (0 : Fin (m + 2)) a)
                    (f3Mul (A (0 : Fin (m + 2)) b)
                      (f3Det (minor0 ⟨a.1, by omega⟩ (minor0 b A))))) := by
              rw [← f3Mul_assoc (A (0 : Fin (m + 2)) a),
                  f3Mul_comm (A (0 : Fin (m + 2)) a) (f3Sign (b.1 - 1)),
                  f3Mul_assoc (f3Sign (b.1 - 1)), ← f3Mul_assoc (f3Sign a.1)]
            have hcomm2 :
                f3Mul (f3Sign b.1) (f3Mul (A (0 : Fin (m + 2)) b)
                  (f3Mul (f3Sign a.1) (f3Mul (A (0 : Fin (m + 2)) a)
                    (f3Det (minor0 ⟨a.1, by omega⟩ (minor0 b A)))))) =
                f3Mul (f3Mul (f3Sign b.1) (f3Sign a.1))
                  (f3Mul (A (0 : Fin (m + 2)) a)
                    (f3Mul (A (0 : Fin (m + 2)) b)
                      (f3Det (minor0 ⟨a.1, by omega⟩ (minor0 b A))))) := by
              rw [← f3Mul_assoc (A (0 : Fin (m + 2)) b),
                  f3Mul_comm (A (0 : Fin (m + 2)) b) (f3Sign a.1),
                  f3Mul_assoc (f3Sign a.1), ← f3Mul_assoc (f3Sign b.1),
                  ← f3Mul_assoc (A (0 : Fin (m + 2)) b),
                  f3Mul_comm (A (0 : Fin (m + 2)) b) (A (0 : Fin (m + 2)) a),
                  f3Mul_assoc (A (0 : Fin (m + 2)) a)]
            rw [hcomm, hcomm2, hsign, f3Mul_neg_left, f3Add_comm, f3Add_neg]
          dsimp [T]
          rcases Decidable.em (p.1 < q.1) with hlt | hlt
          · rw [dif_pos hlt, dif_neg (by omega : ¬ q.1 < p.1), dif_pos hlt]
            exact hpair p q hlt
          · rcases Decidable.em (q.1 < p.1) with hgt | hgt
            · rw [dif_neg hlt, dif_pos hgt, dif_pos hgt, f3Add_comm]
              exact hpair q p hgt
            · rw [dif_neg hlt, dif_neg hgt, dif_neg hgt, dif_neg hlt]; rfl
        apply f3Add_self_eq_zero
        conv =>
          lhs
          arg 2
          rw [finSum_swap .z0 f3Add f3Add_assoc f3Add_comm f3Zero_add]
        rw [← finSum_add .z0 f3Add f3Add_assoc f3Add_comm f3Zero_add]
        apply finSum_zero .z0 f3Add rfl
        intro p
        rw [← finSum_add .z0 f3Add f3Add_assoc f3Add_comm f3Zero_add]
        apply finSum_zero .z0 f3Add rfl
        intro q
        exact hanti p q
    | succ r =>
      dsimp [f3Det]
      exact finSum_zero .z0 f3Add rfl (fun j : Fin (n + 1) => f3Mul (f3Sign j.1) (f3Mul (A ⟨0, Nat.zero_lt_succ n⟩ j) (f3Det (minor0 j A)))) (fun j => by
        have hih : f3Det (minor0 j A) = .z0 :=
          ih (minor0 j A) r (by omega) (fun c => heq (skipIdx j c))
        rw [hih, f3Mul_zero, f3Mul_zero])

private def swapRows {n : Nat} (A : F3Mat n) (r₁ r₂ : Fin n) : F3Mat n :=
  fun i j => if i = r₁ then A r₂ j else if i = r₂ then A r₁ j else A i j

private theorem f3Det_swap_adj {n : Nat} (A : F3Mat n) (r : Nat) (hr : r + 1 < n) :
    f3Det (swapRows A ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨r + 1, hr⟩) = f3Neg (f3Det A) := by
  let r0 : Fin n := ⟨r, Nat.lt_of_succ_lt hr⟩
  let r1 : Fin n := ⟨r + 1, hr⟩
  have hne : r0 ≠ r1 := fun h => by have hv : r = r + 1 := (by injection h); omega
  let u := A r0
  let v := A r1
  let B := setRow (setRow A r0 (fun j => f3Add (u j) (v j))) r1 (fun j => f3Add (u j) (v j))
  have hB0 : f3Det B = .z0 := by
    apply f3Det_adj_eq B r hr
    intro j
    dsimp [B, setRow, r0, r1]
    rw [if_neg hne, if_pos rfl, if_pos rfl]
  have hB1 : f3Det B = f3Add (f3Det (setRow (setRow A r0 u) r1 u))
      (f3Add (f3Det (setRow (setRow A r0 u) r1 v))
        (f3Add (f3Det (setRow (setRow A r0 v) r1 u))
               (f3Det (setRow (setRow A r0 v) r1 v)))) := by
    dsimp [B]
    rw [f3Det_add_row]
    have hset_comm : ∀ (w₁ w₂ : Fin n → F3),
        setRow (setRow A r0 w₁) r1 w₂ = setRow (setRow A r1 w₂) r0 w₁ := by
      intro w₁ w₂; funext i j; dsimp [setRow]
      rcases Decidable.em (i = r0) with rfl | hi0
      · rw [if_neg hne, if_pos rfl, if_pos rfl]
      · rcases Decidable.em (i = r1) with rfl | hi1
        · rw [if_pos rfl, if_neg hi0, if_pos rfl]
        · rw [if_neg hi1, if_neg hi0, if_neg hi0, if_neg hi1]
    rw [hset_comm _ u, hset_comm _ v, f3Det_add_row, f3Det_add_row,
        ← hset_comm u u, ← hset_comm v u, ← hset_comm u v, ← hset_comm v v,
        f3Add_assoc, f3Add_comm (f3Det (setRow (setRow A r0 v) r1 u)),
        ← f3Add_assoc, f3Add_assoc, f3Add_assoc,
        f3Add_comm (f3Det (setRow (setRow A r0 v) r1 v)) (f3Det (setRow (setRow A r0 v) r1 u))]
  have huu : f3Det (setRow (setRow A r0 u) r1 u) = .z0 := by
    apply f3Det_adj_eq _ r hr; intro j; dsimp [setRow, r0, r1]; rw [if_neg hne, if_pos rfl, if_pos rfl]
  have hvv : f3Det (setRow (setRow A r0 v) r1 v) = .z0 := by
    apply f3Det_adj_eq _ r hr; intro j; dsimp [setRow, r0, r1]; rw [if_neg hne, if_pos rfl, if_pos rfl]
  have huv : setRow (setRow A r0 u) r1 v = A := by
    funext i j; dsimp [setRow, u, v]
    rcases Decidable.em (i = r1) with rfl | hi1
    · rw [if_pos rfl]
    · rcases Decidable.em (i = r0) with rfl | hi0
      · rw [if_neg hi1, if_pos rfl]
      · rw [if_neg hi1, if_neg hi0]
  have hvu : setRow (setRow A r0 v) r1 u = swapRows A r0 r1 := by
    funext i j; dsimp [setRow, swapRows, u, v]
    rcases Decidable.em (i = r0) with rfl | hi0
    · rw [if_neg hne, if_pos rfl, if_pos rfl]
    · rcases Decidable.em (i = r1) with rfl | hi1
      · rw [if_pos rfl, if_neg hi0, if_pos rfl]
      · rw [if_neg hi1, if_neg hi0, if_neg hi0, if_neg hi1]
  rw [hB0, huu, hvv, huv, hvu] at hB1
  cases h1 : f3Det A <;> cases h2 : f3Det (swapRows A r0 r1) <;>
  rw [h1, h2] at hB1 <;> first | rfl | cases hB1

private theorem swapRows_symm {n : Nat} (A : F3Mat n) (r₁ r₂ : Fin n) :
    swapRows A r₁ r₂ = swapRows A r₂ r₁ := by
  funext i j; dsimp [swapRows]
  rcases Decidable.em (i = r₁) with rfl | h1
  · rcases Decidable.em (i = r₂) with rfl | h2
    · rw [if_pos rfl]
    · rw [if_pos rfl, if_neg h2, if_pos rfl]
  · rcases Decidable.em (i = r₂) with rfl | h2
    · rw [if_neg h1, if_pos rfl, if_pos rfl]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]

private theorem swapRows_lt_step {n : Nat} (A : F3Mat n) (a b : Nat) (hab : a + 1 < b) (hb : b < n) :
    swapRows A ⟨a, by omega⟩ ⟨b, hb⟩ =
    swapRows (swapRows (swapRows A ⟨a, by omega⟩ ⟨a + 1, by omega⟩)
      ⟨a + 1, by omega⟩ ⟨b, hb⟩) ⟨a, by omega⟩ ⟨a + 1, by omega⟩ := by
  funext i j; dsimp [swapRows]
  have h1 : (⟨a, by omega⟩ : Fin n) ≠ ⟨a + 1, by omega⟩ := fun h => by have hv : a = a + 1 := (by injection h); omega
  have h2 : (⟨a, by omega⟩ : Fin n) ≠ ⟨b, hb⟩ := fun h => by have hv : a = b := (by injection h); omega
  have h3 : (⟨a + 1, by omega⟩ : Fin n) ≠ ⟨b, hb⟩ := fun h => by have hv : a + 1 = b := (by injection h); omega
  rcases Decidable.em (i = ⟨a, by omega⟩) with rfl | hia
  · simp only [h1.symm, h2.symm, h3.symm, ite_true, ite_false]
  · rcases Decidable.em (i = ⟨a + 1, by omega⟩) with rfl | hia1
    · simp only [hia, h1, h2, h3, ite_true, ite_false]
    · rcases Decidable.em (i = ⟨b, hb⟩) with rfl | hib
      · simp only [hia, hia1, h1, h2, h3, h1.symm, ite_true, ite_false]
      · simp only [hia, hia1, hib, ite_false]

private theorem f3Det_swap_rows {n : Nat} (A : F3Mat n) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) :
    f3Det (swapRows A r₁ r₂) = f3Neg (f3Det A) := by
  have hlt : ∀ (d : Nat) (A : F3Mat n) (a b : Nat) (ha : a < n) (hb : b < n),
      a + d + 1 = b → f3Det (swapRows A ⟨a, ha⟩ ⟨b, hb⟩) = f3Neg (f3Det A) := by
    intro d
    induction d with
    | zero =>
      intro A a b ha hb heq
      have hb' : a + 1 < n := by omega
      have hbf : (⟨b, hb⟩ : Fin n) = ⟨a + 1, hb'⟩ := Fin.ext heq.symm
      rw [hbf]
      exact f3Det_swap_adj A a hb'
    | succ d ih =>
      intro A a b ha hb heq
      rw [swapRows_lt_step A a b (by omega) hb,
          f3Det_swap_adj _ a (by omega),
          ih _ (a + 1) b (by omega) hb (by omega),
          f3Det_swap_adj _ a (by omega)]
      cases f3Det A <;> rfl
  rcases Decidable.em (r₁.1 < r₂.1) with h12 | h12
  · exact hlt (r₂.1 - r₁.1 - 1) A r₁.1 r₂.1 r₁.2 r₂.2 (by omega)
  · have h21 : r₂.1 < r₁.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h12) (fun he => hne (Fin.ext he.symm))
    rw [swapRows_symm]
    exact hlt (r₁.1 - r₂.1 - 1) A r₂.1 r₁.1 r₂.2 r₁.2 (by omega)

private theorem f3Det_eq_rows {n : Nat} (A : F3Mat n) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂)
    (heq : ∀ j, A r₁ j = A r₂ j) : f3Det A = .z0 := by
  have hsw : swapRows A r₁ r₂ = A := by
    funext i j; dsimp [swapRows]
    rcases Decidable.em (i = r₁) with rfl | h1
    · rw [if_pos rfl, heq j]
    · rcases Decidable.em (i = r₂) with rfl | h2
      · rw [if_neg h1, if_pos rfl, (heq j).symm]
      · rw [if_neg h1, if_neg h2]
  have hneg := f3Det_swap_rows A r₁ r₂ hne
  rw [hsw] at hneg
  cases hd : f3Det A <;> rw [hd] at hneg <;> first | rfl | cases hneg

private def addRowMul {n : Nat} (A : F3Mat n) (r₁ r₂ : Fin n) (c : F3) : F3Mat n :=
  setRow A r₁ (fun j => f3Add (A r₁ j) (f3Mul c (A r₂ j)))

private theorem f3Det_addRowMul {n : Nat} (A : F3Mat n) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) (c : F3) :
    f3Det (addRowMul A r₁ r₂ c) = f3Det A := by
  dsimp [addRowMul]
  rw [f3Det_add_row, setRow_self, f3Det_smul_row]
  have hz : f3Det (setRow A r₁ (fun j => A r₂ j)) = .z0 := by
    apply f3Det_eq_rows _ r₁ r₂ hne
    intro j; dsimp [setRow]; rw [if_pos rfl, if_neg hne.symm]
  rw [hz, f3Mul_zero, f3Add_zero]

private theorem matMul_swapRows {n : Nat} (A B : F3Mat n) (r₁ r₂ : Fin n) :
    f3MatMul (swapRows A r₁ r₂) B = swapRows (f3MatMul A B) r₁ r₂ := by
  funext i j; dsimp [f3MatMul, swapRows]
  rcases Decidable.em (i = r₁) with rfl | h1
  · rw [if_pos rfl]; apply finSum_congr; intro k; rw [if_pos rfl]
  · rcases Decidable.em (i = r₂) with rfl | h2
    · rw [if_neg h1, if_pos rfl]; apply finSum_congr; intro k; rw [if_neg h1, if_pos rfl]
    · rw [if_neg h1, if_neg h2]; apply finSum_congr; intro k; rw [if_neg h1, if_neg h2]

private theorem matMul_addRowMul {n : Nat} (A B : F3Mat n) (r₁ r₂ : Fin n) (c : F3) :
    f3MatMul (addRowMul A r₁ r₂ c) B = addRowMul (f3MatMul A B) r₁ r₂ c := by
  funext i j; dsimp [f3MatMul, addRowMul, setRow]
  rcases Decidable.em (i = r₁) with rfl | h1
  · rw [if_pos rfl]
    rw [finSum_congr .z0 f3Add (g := fun k => f3Add (f3Mul (A i k) (B k j)) (f3Mul c (f3Mul (A r₂ k) (B k j))))
          (fun k => by rw [if_pos rfl, f3Right_distrib, f3Mul_assoc]),
        finSum_add .z0 f3Add f3Add_assoc f3Add_comm f3Zero_add,
        ← finSum_map .z0 f3Add .z0 f3Add (f3Mul c) (f3Mul_zero c) (f3Left_distrib c)]
  · rw [if_neg h1]; apply finSum_congr; intro k; rw [if_neg h1]

private theorem matMul_smul_row {n : Nat} (A B : F3Mat n) (r : Fin n) (c : F3) :
    f3MatMul (setRow A r (fun j => f3Mul c (A r j))) B =
    setRow (f3MatMul A B) r (fun j => f3Mul c (f3MatMul A B r j)) := by
  funext i j; dsimp [f3MatMul, setRow]
  rcases Decidable.em (i = r) with rfl | h1
  · rw [if_pos rfl]
    rw [finSum_congr .z0 f3Add (g := fun k => f3Mul c (f3Mul (A i k) (B k j)))
          (fun k => by rw [if_pos rfl, f3Mul_assoc]),
        ← finSum_map .z0 f3Add .z0 f3Add (f3Mul c) (f3Mul_zero c) (f3Left_distrib c)]
  · rw [if_neg h1]; apply finSum_congr; intro k; rw [if_neg h1]

private def findNonzeroFrom {m : Nat} (v : Fin m → F3) : (s : Nat) → Option {i : Fin m // s ≤ i.1 ∧ v i ≠ .z0}
  | s =>
    if h : s < m then
      match f3DecEq (v ⟨s, h⟩) .z0 with
      | isFalse hne => some ⟨⟨s, h⟩, Nat.le_refl s, hne⟩
      | isTrue _ =>
        match findNonzeroFrom v (s + 1) with
        | some ⟨i, hi, hne⟩ => some ⟨i, Nat.le_of_succ_le hi, hne⟩
        | none => none
    else none
termination_by s => m - s

private theorem findNonzeroFrom_none {m : Nat} (v : Fin m → F3) (s : Nat)
    (hnone : findNonzeroFrom v s = none) :
    ∀ i : Fin m, s ≤ i.1 → v i = .z0 := by
  intro i hi
  have hrec : ∀ (d : Nat) (s : Nat), m - s = d → findNonzeroFrom v s = none → s ≤ i.1 → v i = .z0 := by
    intro d
    induction d with
    | zero => intro s hd _ hsi; exact False.elim (by omega)
    | succ d ih =>
      intro s hd hnone hsi
      have hsm : s < m := by omega
      unfold findNonzeroFrom at hnone
      rw [dif_pos hsm] at hnone
      cases hdec : f3DecEq (v ⟨s, hsm⟩) .z0 with
      | isFalse hne => rw [hdec] at hnone; cases hnone
      | isTrue heq =>
        rw [hdec] at hnone
        rcases Decidable.em (i.1 = s) with his | his
        · have hif : i = ⟨s, hsm⟩ := Fin.ext his
          rw [hif]; exact heq
        · cases hnext : findNonzeroFrom v (s + 1) with
          | some w =>
            rcases w with ⟨i', hi', hne'⟩
            rw [hnext] at hnone; cases hnone
          | none => exact ih (s + 1) (by omega) hnext (by omega)
  exact hrec (m - s) s rfl hnone hi

private theorem elim_dep_prop {m : Nat} (P : F3Mat m → Prop)
    (hswap : ∀ M r₁ r₂, r₁ ≠ r₂ → P (swapRows M r₁ r₂) → P M)
    (hadd : ∀ M r₁ r₂ c, r₁ ≠ r₂ → P (addRowMul M r₁ r₂ c) → P M)
    (hzero : ∀ M r, (∀ j, M r j = .z0) → P M) :
    ∀ (k s : Nat), k < m - s →
      ∀ (M : F3Mat m),
        (∀ (i j : Fin m), s ≤ i.1 → (j.1 = 0 ∨ k < j.1) → M i j = .z0) →
        P M := by
  intro k
  induction k with
  | zero =>
    intro s hs M hM
    have hsm : s < m := by omega
    apply hzero M ⟨s, hsm⟩
    intro j
    apply hM ⟨s, hsm⟩ j (Nat.le_refl s)
    omega
  | succ k ih =>
    intro s hs M hM
    have hsm : s < m := by omega
    have hkm : k + 1 < m := by omega
    let col : Fin m := ⟨k + 1, hkm⟩
    cases hfind : findNonzeroFrom (fun i => M i col) s with
    | none =>
      have hall := findNonzeroFrom_none (fun i => M i col) s hfind
      apply ih s (by omega) M
      intro i j hi hj
      rcases hj with hj0 | hjk
      · exact hM i j hi (Or.inl hj0)
      · rcases Decidable.em (j.1 = k + 1) with hjeq | hjne
        · have hjf : j = col := Fin.ext hjeq
          rw [hjf]; exact hall i hi
        · exact hM i j hi (Or.inr (by omega))
    | some w =>
      rcases w with ⟨p, hps, hpne⟩
      -- First bring pivot row p to row s
      let rs : Fin m := ⟨s, hsm⟩
      let M1 : F3Mat m := if p = rs then M else swapRows M p rs
      have hM1_imp : P M1 → P M := by
        dsimp [M1]
        rcases Decidable.em (p = rs) with hpr | hpr
        · rw [if_pos hpr]; exact id
        · rw [if_neg hpr]; exact hswap M p rs hpr
      have hM1_piv : M1 rs col ≠ .z0 := by
        dsimp [M1]
        rcases Decidable.em (p = rs) with rfl | hpr
        · rw [if_pos rfl]; exact hpne
        · rw [if_neg hpr]; dsimp [swapRows]; rw [if_neg (fun h => hpr h.symm), if_pos rfl]; exact hpne
      have hM1_van : ∀ (i j : Fin m), s ≤ i.1 → (j.1 = 0 ∨ k + 1 < j.1) → M1 i j = .z0 := by
        intro i j hi hj
        dsimp [M1]
        rcases Decidable.em (p = rs) with rfl | hpr
        · rw [if_pos rfl]; exact hM i j hi hj
        · rw [if_neg hpr]; dsimp [swapRows]
          rcases Decidable.em (i = p) with rfl | hip
          · rw [if_pos rfl]; exact hM rs j (Nat.le_refl s) hj
          · rcases Decidable.em (i = rs) with rfl | hirs
            · rw [if_neg hip, if_pos rfl]; exact hM p j hps hj
            · rw [if_neg hip, if_neg hirs]; exact hM i j hi hj
      -- Clear column `col` in rows `s + 1 .. m - 1` by induction on `t`
      have hclear : ∀ (t : Nat), t ≤ m →
          ∀ (N : F3Mat m),
            N rs col ≠ .z0 →
            (∀ (i j : Fin m), s ≤ i.1 → (j.1 = 0 ∨ k + 1 < j.1) → N i j = .z0) →
            (∀ (i : Fin m), s + 1 ≤ i.1 → t ≤ i.1 → N i col = .z0) →
            P N := by
        intro t ht
        induction t with
        | zero =>
          intro N _ hNvan hNcol
          apply ih (s + 1) (by omega) N
          intro i j hi hj
          rcases hj with hj0 | hjk
          · exact hNvan i j (by omega) (Or.inl hj0)
          · rcases Decidable.em (j.1 = k + 1) with hjeq | hjne
            · have hjf : j = col := Fin.ext hjeq
              rw [hjf]; exact hNcol i hi (Nat.zero_le _)
            · exact hNvan i j (by omega) (Or.inr (by omega))
        | succ t iht =>
          intro N hNpiv hNvan hNcol
          rcases Decidable.em (s + 1 ≤ t) with hst | hst
          · let rt : Fin m := ⟨t, ht⟩
            have hne_ts : rt ≠ rs := fun h => by have hv : t = s := (by injection h); omega
            let c := f3Neg (f3Mul (N rt col) (N rs col))
            let N' := addRowMul N rt rs c
            apply hadd N rt rs c hne_ts
            apply iht (Nat.le_of_succ_le ht) N'
            · dsimp [N', addRowMul, setRow]; rw [if_neg hne_ts.symm]; exact hNpiv
            · intro i j hi hj
              dsimp [N', addRowMul, setRow]
              rcases Decidable.em (i = rt) with rfl | hirt
              · rw [if_pos rfl, hNvan rt j hi hj, hNvan rs j (Nat.le_refl s) hj, f3Mul_zero, f3Add_zero]
              · rw [if_neg hirt]; exact hNvan i j hi hj
            · intro i hi1 hit
              dsimp [N', addRowMul, setRow]
              rcases Decidable.em (i = rt) with rfl | hirt
              · rw [if_pos rfl]
                dsimp [c]
                rw [f3Mul_neg_left, f3Mul_assoc, f3Mul_self_of_ne_zero hNpiv, f3Mul_one, f3Add_neg]
              · rw [if_neg hirt]
                exact hNcol i hi1 (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hit (fun he => hirt (Fin.ext he.symm))))
          · apply iht (Nat.le_of_succ_le ht) N hNpiv hNvan
            intro i hi1 hit
            exact hNcol i hi1 (by omega)
      exact hM1_imp (hclear m (Nat.le_refl m) M1 hM1_piv hM1_van (fun i _ him => False.elim (Nat.not_lt.mpr him i.2)))

private theorem f3Det_block1 {n : Nat} (D B : F3Mat (n + 1))
    (h00 : D ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ = .z1)
    (h0r : ∀ j : Fin n, D ⟨0, Nat.zero_lt_succ n⟩ ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ = .z0)
    (hc0 : ∀ i : Fin n, D ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ ⟨0, Nat.zero_lt_succ n⟩ = .z0)
    (ih : ∀ A' B' : F3Mat n, f3Det (f3MatMul A' B') = f3Mul (f3Det A') (f3Det B')) :
    f3Det (f3MatMul D B) = f3Mul (f3Det D) (f3Det B) := by
  let A' : F3Mat n := minor0 ⟨0, Nat.zero_lt_succ n⟩ D
  have hDetD : f3Det D = f3Det A' := by
    dsimp [f3Det]
    rw [finSum_single .z0 f3Add f3Zero_add f3Add_zero (0 : Fin (n + 1)) _ (fun j hj => by
      have hjne : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      have hjf : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h0j : D (0 : Fin (n + 1)) j = .z0 := by rw [hjf]; exact h0r ⟨j.1 - 1, by omega⟩
      rw [h0j, f3Zero_mul, f3Mul_zero])]
    have h00' : D (0 : Fin (n + 1)) (0 : Fin (n + 1)) = .z1 := h00
    rw [h00', f3One_mul]; exact f3One_mul _
  have hrow0 : ∀ j : Fin (n + 1), f3MatMul D B (0 : Fin (n + 1)) j = B (0 : Fin (n + 1)) j := by
    intro j; dsimp [f3MatMul]
    rw [finSum_single .z0 f3Add f3Zero_add f3Add_zero (0 : Fin (n + 1)) _ (fun k hk => by
      have hkne : k.1 ≠ 0 := fun h => hk (Fin.ext h)
      have hkf : k = ⟨(k.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h0k : D (0 : Fin (n + 1)) k = .z0 := by rw [hkf]; exact h0r ⟨k.1 - 1, by omega⟩
      rw [h0k, f3Zero_mul])]
    have h00' : D (0 : Fin (n + 1)) (0 : Fin (n + 1)) = .z1 := h00
    rw [h00', f3One_mul]
  have hmin : ∀ j : Fin (n + 1), minor0 j (f3MatMul D B) = f3MatMul A' (minor0 j B) := by
    intro j; funext r c
    dsimp [minor0, f3MatMul, A']
    have hskip0 : ∀ k : Fin n, skipIdx (0 : Fin (n + 1)) k = ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩ := by
      intro k; dsimp [skipIdx]
    rw [finSum_skip .z0 f3Add f3Zero_add f3Add_zero (0 : Fin (n + 1)) _ (by
      have hcr : D ⟨r.1 + 1, Nat.add_lt_add_right r.2 1⟩ (0 : Fin (n + 1)) = .z0 := hc0 r
      rw [hcr, f3Zero_mul])]
    apply finSum_congr
    intro k
    rw [hskip0 k]
  rw [hDetD]
  dsimp [f3Det]
  rw [finSum_map .z0 f3Add .z0 f3Add (f3Mul (f3Det A')) (f3Mul_zero _) (f3Left_distrib _)]
  apply finSum_congr
  intro j
  rw [hrow0 j, hmin j, ih A' (minor0 j B)]
  rw [← f3Mul_assoc (B (0 : Fin (n + 1)) j), f3Mul_comm (B (0 : Fin (n + 1)) j) (f3Det A'),
      f3Mul_assoc (f3Det A'), ← f3Mul_assoc (f3Sign j.1),
      f3Mul_comm (f3Sign j.1) (f3Det A'), f3Mul_assoc (f3Det A')]

private theorem f3Det_mul {n : Nat} (A B : F3Mat n) :
    f3Det (f3MatMul A B) = f3Mul (f3Det A) (f3Det B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let z0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    cases hfind : findNonzeroFrom (fun i => A i z0) 0 with
    | none =>
      have hall := findNonzeroFrom_none (fun i => A i z0) 0 hfind
      have hboth : f3Det A = .z0 ∧ f3Det (f3MatMul A B) = .z0 := by
        refine elim_dep_prop (fun M => f3Det M = .z0 ∧ f3Det (f3MatMul M B) = .z0) ?_ ?_ ?_ n 0 (Nat.lt_succ_self n) A ?_
        · intro M r₁ r₂ hne h
          rw [f3Det_swap_rows M r₁ r₂ hne, matMul_swapRows, f3Det_swap_rows _ r₁ r₂ hne] at h
          exact ⟨f3Neg_eq_zero h.1, f3Neg_eq_zero h.2⟩
        · intro M r₁ r₂ c hne h
          rw [f3Det_addRowMul M r₁ r₂ hne c, matMul_addRowMul, f3Det_addRowMul _ r₁ r₂ hne c] at h
          exact h
        · intro M r hr
          refine ⟨f3Det_zero_row M r hr, f3Det_zero_row (f3MatMul M B) r (fun j => ?_)⟩
          dsimp [f3MatMul]
          apply finSum_zero .z0 f3Add rfl; intro k; rw [hr k, f3Zero_mul]
        · intro i j _ hj
          rcases hj with hj0 | hjn
          · have hjf : j = z0 := Fin.ext hj0
            rw [hjf]; exact hall i (Nat.zero_le _)
          · exact False.elim (by omega)
      rw [hboth.1, hboth.2, f3Zero_mul]
    | some w =>
      rcases w with ⟨p, _, hpne⟩
      -- Step 1: Bring pivot row p to row 0
      let A1 : F3Mat (n + 1) := if p = z0 then A else swapRows A p z0
      have h1_imp : f3Det (f3MatMul A1 B) = f3Mul (f3Det A1) (f3Det B) →
          f3Det (f3MatMul A B) = f3Mul (f3Det A) (f3Det B) := by
        dsimp [A1]
        rcases Decidable.em (p = z0) with hpeq | hpeq
        · rw [if_pos hpeq]; exact id
        · rw [if_neg hpeq, matMul_swapRows, f3Det_swap_rows _ p z0 hpeq,
              f3Det_swap_rows A p z0 hpeq, f3Mul_neg_left]
          intro h
          have h2 := congrArg f3Neg h
          cases hL : f3Det (f3MatMul A B) <;> cases hR : f3Mul (f3Det A) (f3Det B) <;>
          rw [hL, hR] at h2 <;> first | rfl | cases h2
      have hA1_piv : A1 z0 z0 ≠ .z0 := by
        dsimp [A1]
        rcases Decidable.em (p = z0) with rfl | hpeq
        · rw [if_pos rfl]; exact hpne
        · rw [if_neg hpeq]; dsimp [swapRows]; rw [if_neg (fun h => hpeq h.symm)]; exact hpne
      -- Step 2: Scale row 0 by `A1 z0 z0` (its own inverse in 𝔽₃!)
      let c0 := A1 z0 z0
      let A2 := setRow A1 z0 (fun j => f3Mul c0 (A1 z0 j))
      have h2_imp : f3Det (f3MatMul A2 B) = f3Mul (f3Det A2) (f3Det B) →
          f3Det (f3MatMul A1 B) = f3Mul (f3Det A1) (f3Det B) := by
        dsimp [A2]
        rw [matMul_smul_row, f3Det_smul_row, setRow_self, f3Det_smul_row, setRow_self, f3Mul_assoc]
        intro h
        have h2 := congrArg (f3Mul c0) h
        rw [← f3Mul_assoc, ← f3Mul_assoc, f3Mul_self_of_ne_zero hA1_piv, f3One_mul, f3One_mul] at h2
        exact h2
      have hA2_00 : A2 z0 z0 = .z1 := by
        dsimp [A2, setRow, c0]; exact f3Mul_self_of_ne_zero hA1_piv
      -- Step 3: Clear column 0 in rows 1..n
      have hclear_col0 : ∀ (t : Nat), t ≤ n + 1 →
          ∀ (M : F3Mat (n + 1)),
            M z0 z0 = .z1 →
            (∀ i : Fin (n + 1), 1 ≤ i.1 → t ≤ i.1 → M i z0 = .z0) →
            f3Det (f3MatMul M B) = f3Mul (f3Det M) (f3Det B) := by
        intro t ht
        induction t with
        | zero =>
          intro M hM00 hMc0
          -- Now M has column 0 = (1, 0, ..., 0). Clear row 0 (cols 1..n) by factoring M = E * D
          let D : F3Mat (n + 1) := fun i j =>
            if i = z0 then (if j = z0 then .z1 else .z0) else M i j
          -- Show M is obtained from D by adding M 0 j * row j to row 0 (for j = 1..n)
          -- Wait: even simpler! Row 0 of M is (1, v_1, ..., v_n) = row 0 of D + ∑_{k=1}^n M 0 k * e_k?
          -- No: row 0 of M = row 0 of D + (0, M 0 1, ..., M 0 n) — wait, row k of D is M k, NOT e_k!
          -- Instead, directly expand f3Det (f3MatMul M B) by row 0 linearity:
          -- row 0 of M = (1, 0, ..., 0) + (0, M 0 1, ..., M 0 n)
          -- Even cleaner: M = setRow D z0 (fun j => M z0 j), and row 0 of f3MatMul M B is
          -- (B 0) + ∑_{k : Fin n} M 0 (k+1) * (B (k+1))!
          -- Wait: D has D 0 0 = 1, D 0 (k+1) = 0, D (i+1) 0 = 0, so f3Det_block1 applies to D!
          -- And for ANY v : Fin n → F3, let M_v := setRow D z0 (fun j => if j = z0 then .z1 else v (j-1))
          -- Wait: f3MatMul M B has row 0 equal to B 0 + ∑_{k} M 0 (k+1) * B (k+1),
          -- while row (i+1) of f3MatMul M B is ∑_{k} M (i+1) (k+1) * B (k+1)!
          -- Wait: if M has det 0, we still get f3Det (f3MatMul M B) = f3Mul (f3Det M) (f3Det B)
          -- by row-0 linearity of f3Det!
          -- Check: f3Det M = f3Det D (since M and D only differ in row 0, cols 1..n, and col 0 of M is (1,0,...,0),
          -- so minor0 j M for j > 0 has column 0 all zero => f3Det (minor0 j M) = 0!).
          -- WAIT A SECOND!!
          -- Look at f3Det (f3MatMul M B):
          -- Let M0 := D, and let W := setRow D z0 (fun j => if j = z0 then .z0 else M z0 j).
          -- Wait: M = setRow D z0 (fun j => f3Add (D z0 j) (W z0 j))!
          -- And f3MatMul M B = setRow (f3MatMul D B) z0 (fun j => f3Add (f3MatMul D B z0 j) (f3MatMul W B z0 j))!
          -- What is f3Det (f3MatMul W B)?
          -- W has column 0 ALL ZERO (W 0 0 = 0 and W (i+1) 0 = M (i+1) 0 = 0)!
          -- So by `elim_dep_prop`, f3Det W = .z0 AND f3Det (f3MatMul W B) = .z0!!
          -- Therefore:
          --   f3Det M = f3Add (f3Det D) (f3Det W) = f3Det D
          --   f3Det (f3MatMul M B) = f3Add (f3Det (f3MatMul D B)) (f3Det (f3MatMul W B)) = f3Det (f3MatMul D B)
          --   = f3Mul (f3Det D) (f3Det B) = f3Mul (f3Det M) (f3Det B)!!
          let W : F3Mat (n + 1) := fun i j =>
            if i = z0 then (if j = z0 then .z0 else M z0 j) else M i j
          have hM_eq : M = setRow D z0 (fun j => f3Add (D z0 j) (W z0 j)) := by
            funext i j; dsimp [setRow, D, W]
            rcases Decidable.em (i = z0) with rfl | hi0
            · rw [if_pos rfl]
              rcases Decidable.em (j = z0) with rfl | hj0
              · rw [if_pos rfl, if_pos rfl, f3Add_zero, hM00]
              · rw [if_neg hj0, if_neg hj0, f3Zero_add]
            · rw [if_neg hi0, if_neg hi0]
          have hMB_eq : f3MatMul M B = setRow (f3MatMul D B) z0
              (fun j => f3Add (f3MatMul D B z0 j) (f3MatMul W B z0 j)) := by
            funext i j; dsimp [setRow, f3MatMul]
            rcases Decidable.em (i = z0) with rfl | hi0
            · rw [if_pos rfl, ← finSum_add .z0 f3Add f3Add_assoc f3Add_comm f3Zero_add]
              apply finSum_congr; intro k
              rw [← f3Right_distrib]
              dsimp [D, W]
              rcases Decidable.em (k = z0) with rfl | hk0
              · rw [if_pos rfl, if_pos rfl, f3Add_zero, hM00]
              · rw [if_neg hk0, if_neg hk0, f3Zero_add]
            · rw [if_neg hi0]
              apply finSum_congr; intro k
              dsimp [D]; rw [if_neg hi0]
          have hW_col0 : ∀ i : Fin (n + 1), W i z0 = .z0 := by
            intro i; dsimp [W]
            rcases Decidable.em (i = z0) with rfl | hi0
            · rfl
            · rw [if_neg hi0]
              exact hMc0 i (Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))) (Nat.zero_le _)
          have hW_both : f3Det W = .z0 ∧ f3Det (f3MatMul W B) = .z0 := by
            refine elim_dep_prop (fun N => f3Det N = .z0 ∧ f3Det (f3MatMul N B) = .z0) ?_ ?_ ?_ n 0 (Nat.lt_succ_self n) W ?_
            · intro N r₁ r₂ hne h
              rw [f3Det_swap_rows N r₁ r₂ hne, matMul_swapRows, f3Det_swap_rows _ r₁ r₂ hne] at h
              exact ⟨f3Neg_eq_zero h.1, f3Neg_eq_zero h.2⟩
            · intro N r₁ r₂ c hne h
              rw [f3Det_addRowMul N r₁ r₂ hne c, matMul_addRowMul, f3Det_addRowMul _ r₁ r₂ hne c] at h
              exact h
            · intro N r hr
              refine ⟨f3Det_zero_row N r hr, f3Det_zero_row (f3MatMul N B) r (fun j => ?_)⟩
              dsimp [f3MatMul]
              apply finSum_zero .z0 f3Add rfl; intro k; rw [hr k, f3Zero_mul]
            · intro i j _ hj
              rcases hj with hj0 | hjn
              · have hjf : j = z0 := Fin.ext hj0
                rw [hjf]; exact hW_col0 i
              · exact False.elim (by omega)
          have hDW : setRow D z0 (fun j => W z0 j) = W := by
            funext i j; dsimp [setRow, D, W]
            rcases Decidable.em (i = z0) with rfl | hi0
            · rfl
            · rw [if_neg hi0, if_neg hi0, if_neg hi0]
          have hDWB : setRow (f3MatMul D B) z0 (fun j => f3MatMul W B z0 j) = f3MatMul W B := by
            funext i j; dsimp [setRow, f3MatMul]
            rcases Decidable.em (i = z0) with rfl | hi0
            · rw [if_pos rfl]
            · rw [if_neg hi0]; apply finSum_congr; intro k; dsimp [D, W]; rw [if_neg hi0, if_neg hi0]
          have hDetM : f3Det M = f3Det D := by
            rw [hM_eq, f3Det_add_row, setRow_self, hDW, hW_both.1, f3Add_zero]
          have hDetMB : f3Det (f3MatMul M B) = f3Det (f3MatMul D B) := by
            rw [hMB_eq, f3Det_add_row, setRow_self, hDWB, hW_both.2, f3Add_zero]
          rw [hDetM, hDetMB]
          exact f3Det_block1 D B
            (by dsimp [D, z0])
            (fun j => by dsimp [D, z0])
            (fun i => by
              dsimp [D, z0]
              exact hMc0 ⟨i.1 + 1, Nat.add_lt_add_right i.2 1⟩ (Nat.succ_le_succ (Nat.zero_le _)) (Nat.zero_le _))
            ih
        | succ t iht =>
          intro M hM00 hMc0
          rcases Decidable.em (1 ≤ t) with ht1 | ht1
          · let rt : Fin (n + 1) := ⟨t, ht⟩
            have hne_tz : rt ≠ z0 := fun h => by have hv : t = 0 := (by injection h); omega
            let c := f3Neg (M rt z0)
            let M' := addRowMul M rt z0 c
            have hstep : f3Det (f3MatMul M' B) = f3Mul (f3Det M') (f3Det B) := by
              apply iht (Nat.le_of_succ_le ht) M'
              · dsimp [M', addRowMul, setRow]; rw [if_neg hne_tz.symm]; exact hM00
              · intro i hi1 hit
                dsimp [M', addRowMul, setRow]
                rcases Decidable.em (i = rt) with rfl | hirt
                · rw [if_pos rfl, hM00, f3Mul_one]; exact f3Add_neg _
                · rw [if_neg hirt]
                  exact hMc0 i hi1 (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hit (fun he => hirt (Fin.ext he.symm))))
            rw [matMul_addRowMul, f3Det_addRowMul _ rt z0 hne_tz c, f3Det_addRowMul M rt z0 hne_tz c] at hstep
            exact hstep
          · exact iht (Nat.le_of_succ_le ht) M hM00 (fun i hi1 _ => hMc0 i hi1 (by omega))
      exact h1_imp (h2_imp (hclear_col0 (n + 1) (Nat.le_refl _) A2 hA2_00
        (fun i _ him => False.elim (Nat.not_lt.mpr him i.2))))

private theorem f3Det_id (n : Nat) : f3Det (f3MatId n) = .z1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [f3Det]
    rw [finSum_single .z0 f3Add f3Zero_add f3Add_zero (0 : Fin (n + 1)) _ (fun j hj => by
      dsimp [f3MatId]; rw [if_neg hj.symm, f3Zero_mul, f3Mul_zero])]
    have hmin : minor0 (0 : Fin (n + 1)) (f3MatId (n + 1)) = f3MatId n := by
      funext r c
      have hsk : skipIdx (0 : Fin (n + 1)) c = ⟨c.1 + 1, Nat.add_lt_add_right c.2 1⟩ := rfl
      dsimp [minor0, f3MatId]
      rw [hsk]
      rcases Decidable.em (r = c) with rfl | hne
      · rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hne, if_neg (fun h => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))]
    rw [hmin, ih]; rfl

private theorem f3Det_stab {n : Nat} (A : GLMatrix F3Ring n) (B : GLMatrix F3Ring (n + 1))
    (hst : IsGLStab A B) : f3Det B.val = f3Det A.val := by
  have hgen : ∀ (m : Nat) (X : F3Mat m) (Y : F3Mat (m + 1)),
      (∀ i j : Fin (m + 1), Y i j =
        if hi : i.1 < m then
          if hj : j.1 < m then X ⟨i.1, hi⟩ ⟨j.1, hj⟩ else .z0
        else if j.1 < m then .z0 else .z1) →
      f3Det Y = f3Det X := by
    intro m
    induction m with
    | zero =>
      intro X Y hY
      change f3Add .z0 (f3Mul .z1 (f3Mul (Y (0 : Fin 1) (0 : Fin 1)) .z1)) = .z1
      have h00 : Y (0 : Fin 1) (0 : Fin 1) = .z1 := by rw [hY]; rfl
      rw [h00]; rfl
    | succ m ih =>
      intro X Y hY
      have h0lt : (0 : Fin (m + 2)).1 < m + 1 := Nat.zero_lt_succ m
      have hlast : Y (0 : Fin (m + 2)) ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = .z0 := by
        rw [hY, dif_pos h0lt, dif_neg (Nat.lt_irrefl _)]
      change f3Add (finSum .z0 f3Add (fun j : Fin (m + 1) =>
          f3Mul (f3Sign j.1) (f3Mul (Y (0 : Fin (m + 2)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
            (f3Det (minor0 ⟨j.1, Nat.lt_succ_of_lt j.2⟩ Y)))))
        (f3Mul (f3Sign (m + 1)) (f3Mul (Y (0 : Fin (m + 2)) ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
          (f3Det (minor0 ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ Y)))) =
        finSum .z0 f3Add (fun j : Fin (m + 1) =>
          f3Mul (f3Sign j.1) (f3Mul (X (0 : Fin (m + 1)) j) (f3Det (minor0 j X))))
      rw [hlast, f3Zero_mul, f3Mul_zero, f3Add_zero]
      apply finSum_congr
      intro j
      have hjlt : j.1 < m + 1 := j.2
      have h0j : Y (0 : Fin (m + 2)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = X (0 : Fin (m + 1)) j := by
        rw [hY, dif_pos h0lt, dif_pos hjlt]; rfl
      rw [h0j]
      congr 2
      apply ih (minor0 j X) (minor0 ⟨j.1, Nat.lt_succ_of_lt j.2⟩ Y)
      intro r c
      dsimp [minor0]
      rw [hY]
      rcases Decidable.em (r.1 < m) with hr | hr
      · have hr' : r.1 + 1 < m + 1 := Nat.add_lt_add_right hr 1
        rw [dif_pos hr', dif_pos hr]
        rcases Decidable.em (c.1 < m) with hc | hc
        · have hsk : (skipIdx ⟨j.1, Nat.lt_succ_of_lt j.2⟩ c).1 < m + 1 := by
            dsimp [skipIdx]
            rcases Decidable.em (c.1 < j.1) with hcj | hcj
            · rw [if_pos hcj]; dsimp only; omega
            · rw [if_neg hcj]; dsimp only; omega
          rw [dif_pos hsk, dif_pos hc]
          congr 1
          apply Fin.ext
          dsimp only [skipIdx]
          rcases Decidable.em (c.1 < j.1) with hcj | hcj
          · rw [if_pos hcj, if_pos hcj]
          · rw [if_neg hcj, if_neg hcj]
        · have hceq : c.1 = m := by omega
          have hnotlt : ¬ c.1 < j.1 := by omega
          have hsk : ¬ (skipIdx ⟨j.1, Nat.lt_succ_of_lt j.2⟩ c).1 < m + 1 := by
            dsimp [skipIdx]; rw [if_neg hnotlt]; dsimp only; omega
          rw [dif_neg hsk, dif_neg hc]
      · have hr' : ¬ r.1 + 1 < m + 1 := by omega
        rw [dif_neg hr', dif_neg hr]
        rcases Decidable.em (c.1 < m) with hc | hc
        · have hsk : (skipIdx ⟨j.1, Nat.lt_succ_of_lt j.2⟩ c).1 < m + 1 := by
            dsimp [skipIdx]
            rcases Decidable.em (c.1 < j.1) with hcj | hcj
            · rw [if_pos hcj]; dsimp only; omega
            · rw [if_neg hcj]; dsimp only; omega
          rw [if_pos hsk, if_pos hc]
        · have hnotlt : ¬ c.1 < j.1 := by omega
          have hsk : ¬ (skipIdx ⟨j.1, Nat.lt_succ_of_lt j.2⟩ c).1 < m + 1 := by
            dsimp [skipIdx]; rw [if_neg hnotlt]; dsimp only; omega
          rw [if_neg hsk, if_neg hc]
  exact hgen n A.val B.val hst

private theorem f3Det_elem {n : Nat} (p q : Fin n) (hne : p ≠ q) (r : F3) (E : GLMatrix F3Ring n)
    (hE : IsElemMat p q hne r E) : f3Det E.val = .z1 := by
  have hEq : (E.val : F3Mat n) = addRowMul (f3MatId n) p q r := by
    funext i j
    have hij : E.val i j = if i = p ∧ j = q then r else if i = j then .z1 else .z0 := hE i j
    rw [hij]
    dsimp [addRowMul, setRow, f3MatId]
    rcases Decidable.em (i = p) with rfl | hip
    · rw [if_pos rfl]
      rcases Decidable.em (j = q) with rfl | hjq
      · rw [if_pos ⟨rfl, rfl⟩, if_neg hne, if_pos rfl, f3Mul_one, f3Zero_add]
      · have hqj : q ≠ j := fun h => hjq h.symm
        rw [if_neg (fun h => hjq h.2), if_neg hqj, f3Mul_zero, f3Add_zero]
    · rw [if_neg hip, if_neg (fun h => hip h.1)]
  rw [hEq, f3Det_addRowMul _ p q hne r, f3Det_id]

private def Z2AbGroup : AbGroup where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg a := by cases a <;> rfl

private def f3UnitSign : F3 → Bool
  | .z2 => true
  | _ => false

private theorem clause3b_f3_k1 (G : AbGroup) (cls : ∀ {n}, GLMatrix F3Ring n → G.Carrier)
    (hG : IsUsualK1 F3Ring G cls) :
    cls negOneMat1 ≠ G.zero := by
  let φ : ∀ {n}, GLMatrix F3Ring n → Z2AbGroup.Carrier := fun A => f3UnitSign (f3Det A.val)
  have hdet_ne0 : ∀ {n} (A : GLMatrix F3Ring n), f3Det A.val ≠ .z0 := by
    intro n A h0
    have h1 : f3Det (matMul (R := F3Ring) A.val A.inv) = f3Mul (f3Det A.val) (f3Det A.inv) := f3Det_mul A.val A.inv
    have hid : f3Det (matId F3Ring n) = .z1 := f3Det_id n
    rw [A.mul_inv, hid, h0, f3Zero_mul] at h1
    cases h1
  have heq : ∀ {n} (A B : GLMatrix F3Ring n), A.val = B.val → φ A = φ B := by
    intro n A B h; dsimp [φ]; rw [h]
  have hmul : ∀ {n} (A B C : GLMatrix F3Ring n), IsGLMul A B C → φ C = Z2AbGroup.add (φ A) (φ B) := by
    intro n A B C hC
    dsimp [φ, Z2AbGroup]
    have hmul' : f3Det (matMul (R := F3Ring) A.val B.val) = f3Mul (f3Det A.val) (f3Det B.val) := f3Det_mul A.val B.val
    rw [hC, hmul']
    have hA := hdet_ne0 A
    have hB := hdet_ne0 B
    cases h1 : f3Det A.val <;> cases h2 : f3Det B.val
    · exact False.elim (hA h1)
    · exact False.elim (hA h1)
    · exact False.elim (hA h1)
    · exact False.elim (hB h2)
    · rfl
    · rfl
    · exact False.elim (hB h2)
    · rfl
    · rfl
  have hstab : ∀ {n} (A : GLMatrix F3Ring n) (B : GLMatrix F3Ring (n + 1)), IsGLStab A B → φ B = φ A := by
    intro n A B hst; dsimp [φ]; rw [f3Det_stab A B hst]
  have helem : ∀ {n} (p q : Fin n) (hne : p ≠ q) (r : F3Ring.Carrier) (E : GLMatrix F3Ring n),
      IsElemMat p q hne r E → φ E = Z2AbGroup.zero := by
    intro n p q hne r E hE; dsimp [φ, Z2AbGroup]; rw [f3Det_elem p q hne r E hE]; rfl
  rcases hG.univ_exists Z2AbGroup φ heq hmul hstab helem with ⟨ψ, hψ⟩
  intro hzero
  have htrue : ψ.toFun (cls negOneMat1) = true := hψ negOneMat1
  rw [hzero, ψ.map_zero] at htrue
  cases htrue

/-! ## Section 4: Non-Degenerate Negative Witness (Clause 4) -/

private inductive FreeObjRel (C : WaldCat) : K0Expr C → K0Expr C → Prop
  | add_assoc (a b c : K0Expr C) : FreeObjRel C (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b : K0Expr C) : FreeObjRel C (.add a b) (.add b a)
  | zero_add (a : K0Expr C) : FreeObjRel C (.add .zero a) a
  | add_neg (a : K0Expr C) : FreeObjRel C (.add a (.neg a)) .zero
  | add_cong_l {a a' : K0Expr C} (b : K0Expr C) : FreeObjRel C a a' → FreeObjRel C (.add a b) (.add a' b)
  | add_cong_r (a : K0Expr C) {b b' : K0Expr C} : FreeObjRel C b b' → FreeObjRel C (.add a b) (.add a b')
  | neg_cong {a a' : K0Expr C} : FreeObjRel C a a' → FreeObjRel C (.neg a) (.neg a')
  | zero_obj : FreeObjRel C (.obj C.zeroObj) .zero
  | weq {X Y : C.Obj} (f : C.Hom X Y) : C.IsWeq f → FreeObjRel C (.obj X) (.obj Y)

private def FreeObjQuot (C : WaldCat) : Type := Quot (FreeObjRel C)

private def freeObjMk {C : WaldCat} (e : K0Expr C) : FreeObjQuot C := Quot.mk (FreeObjRel C) e

private def freeObjAdd {C : WaldCat} : FreeObjQuot C → FreeObjQuot C → FreeObjQuot C :=
  Quot.lift (fun a => Quot.lift (fun b => freeObjMk (.add a b))
    (fun _ _ h => Quot.sound (.add_cong_r a h)))
    (fun _ _ h => funext fun y => by
      induction y using Quot.ind with | _ b =>
      exact Quot.sound (.add_cong_l b h))

private def freeObjNeg {C : WaldCat} : FreeObjQuot C → FreeObjQuot C :=
  Quot.lift (fun a => freeObjMk (.neg a)) (fun _ _ h => Quot.sound (.neg_cong h))

private def FreeObjAb (C : WaldCat) : AbGroup where
  Carrier := FreeObjQuot C
  zero := freeObjMk .zero
  add := freeObjAdd
  neg := freeObjNeg
  add_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact Quot.sound (.add_assoc a b c)
  add_comm a b := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    exact Quot.sound (.add_comm a b)
  zero_add a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (.zero_add a)
  add_neg a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (.add_neg a)

private def freeObjMapExpr {C D : WaldCat} (F : ExactFunctor C D) : K0Expr C → K0Expr D
  | .zero => .zero
  | .obj X => .obj (F.mapObj X)
  | .add x y => .add (freeObjMapExpr F x) (freeObjMapExpr F y)
  | .neg x => .neg (freeObjMapExpr F x)

private theorem freeObjMapExpr_resp {C D : WaldCat} (F : ExactFunctor C D) {a b : K0Expr C}
    (h : FreeObjRel C a b) :
    freeObjMk (freeObjMapExpr F a) = freeObjMk (freeObjMapExpr F b) := by
  induction h with
  | add_assoc a b c => exact Quot.sound (.add_assoc _ _ _)
  | add_comm a b => exact Quot.sound (.add_comm _ _)
  | zero_add a => exact Quot.sound (.zero_add _)
  | add_neg a => exact Quot.sound (.add_neg _)
  | add_cong_l b _ ih => exact congrArg (fun t => freeObjAdd t (freeObjMk (freeObjMapExpr F b))) ih
  | add_cong_r a _ ih => exact congrArg (freeObjAdd (freeObjMk (freeObjMapExpr F a))) ih
  | neg_cong _ ih => exact congrArg freeObjNeg ih
  | zero_obj =>
    dsimp [freeObjMapExpr]
    rw [F.map_zeroObj]
    exact Quot.sound .zero_obj
  | weq f hf => exact Quot.sound (.weq (F.mapHom f) (F.map_weq hf))

private def freeObjMap {C D : WaldCat} (F : ExactFunctor C D) : AbHom (FreeObjAb C) (FreeObjAb D) where
  toFun := Quot.lift (fun a => freeObjMk (freeObjMapExpr F a)) (fun _ _ h => freeObjMapExpr_resp F h)
  map_zero := rfl
  map_add x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    rfl
  map_neg x := by
    induction x using Quot.ind with | _ a =>
    rfl

private def FreeObjPreInv : PreAdditiveInvariant where
  val := FreeObjAb
  map := @freeObjMap
  map_id C x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => rfl
    | obj X => rfl
    | add x y ihx ihy => exact congrArg₂ freeObjAdd ihx ihy
    | neg x ih => exact congrArg freeObjNeg ih
  map_comp G F x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => rfl
    | obj X => rfl
    | add x y ihx ihy => exact congrArg₂ freeObjAdd ihx ihy
    | neg x ih => exact congrArg freeObjNeg ih
  map_weq {C D F G} α x := by
    induction x using Quot.ind with | _ a =>
    induction a with
    | zero => rfl
    | obj X => exact Quot.sound (.weq (α.app X) (α.isWeq X))
    | add x y ihx ihy => exact congrArg₂ freeObjAdd ihx ihy
    | neg x ih => exact congrArg freeObjNeg ih

private inductive FourObj : Type
  | o0 | o1 | o2 | o3

private inductive FourCof : Type
  | zero
  | splitL (x : FourObj)
  | splitR (x : FourObj)
  | nontrivial

private def FourWald : WaldCat where
  Obj := FourObj
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  comp_assoc _ _ _ := rfl
  id_comp _ := rfl
  comp_id _ := rfl
  zeroObj := .o0
  zeroHom _ _ := PUnit.unit
  zero_id := rfl
  comp_zero _ := rfl
  zero_comp _ := rfl
  IsWeq {a b} _ := a = b
  weq_id _ := rfl
  weq_comp hg hf := hf.trans hg
  CofSeq := FourCof
  src := fun | .zero => .o0 | .splitL x => x | .splitR _ => .o0 | .nontrivial => .o1
  mid := fun | .zero => .o0 | .splitL x => x | .splitR x => x | .nontrivial => .o2
  tgt := fun | .zero => .o0 | .splitL _ => .o0 | .splitR x => x | .nontrivial => .o3
  incl _ := PUnit.unit
  proj _ := PUnit.unit
  proj_incl _ := rfl
  zeroSeq := .zero
  zeroSeq_src := rfl
  zeroSeq_mid := rfl
  zeroSeq_tgt := rfl
  splitLeft := FourCof.splitL
  splitLeft_src _ := rfl
  splitLeft_mid _ := rfl
  splitLeft_tgt _ := rfl
  splitRight := FourCof.splitR
  splitRight_src _ := rfl
  splitRight_mid _ := rfl
  splitRight_tgt _ := rfl

private def fourCountExpr : K0Expr FourWald → Int
  | .zero => 0
  | .obj .o0 => 0
  | .obj .o1 => 1
  | .obj .o2 => 1
  | .obj .o3 => 1
  | .add x y => Int.add (fourCountExpr x) (fourCountExpr y)
  | .neg x => Int.neg (fourCountExpr x)

private theorem fourCountExpr_resp {a b : K0Expr FourWald} (h : FreeObjRel FourWald a b) :
    fourCountExpr a = fourCountExpr b := by
  induction h with
  | add_assoc a b c => exact Int.add_assoc _ _ _
  | add_comm a b => exact Int.add_comm _ _
  | zero_add a => exact Int.zero_add _
  | add_neg a => exact Int.add_right_neg _
  | add_cong_l b _ ih => exact congrArg (fun t => Int.add t (fourCountExpr b)) ih
  | add_cong_r a _ ih => exact congrArg (Int.add (fourCountExpr a)) ih
  | neg_cong _ ih => exact congrArg Int.neg ih
  | zero_obj => rfl
  | weq _ hf => cases hf; rfl

private def fourCount : FreeObjQuot FourWald → Int :=
  Quot.lift fourCountExpr (fun _ _ h => fourCountExpr_resp h)

private theorem clause4_negative_witness :
    ∃ (E : PreAdditiveInvariant) (C : WaldCat)
      (F' F F'' : ExactFunctor PointWald C),
      Nonempty (ExactSeqOfFunctors F' F F'') ∧
      ∃ u : (E.val PointWald).Carrier,
        (E.map F).toFun u ≠ (E.val C).add ((E.map F').toFun u) ((E.map F'').toFun u) := by
  refine ⟨FreeObjPreInv, FourWald,
    evalObj FourWald .o1, evalObj FourWald .o2, evalObj FourWald .o3,
    ⟨{
      seq := fun | false => .zero | true => .nontrivial
      seq_src := fun | false => rfl | true => rfl
      seq_mid := fun | false => rfl | true => rfl
      seq_tgt := fun | false => rfl | true => rfl
    }⟩,
    freeObjMk (.obj true), ?_⟩
  intro heq
  have hc := congrArg fourCount heq
  change (1 : Int) = Int.add 1 1 at hc
  cases hc

end OMA.S_mo_302658.Proof

theorem OMA.solution : type_of% @OMA.S_mo_302658.main :=
  ⟨OMA.S_mo_302658.Proof.clause1_universal_k0,
   OMA.S_mo_302658.Proof.clause2_k1_recovery,
   ⟨OMA.S_mo_302658.Proof.clause3a_pointWald_k0,
    OMA.S_mo_302658.Proof.clause3b_f3_k1⟩,
   OMA.S_mo_302658.Proof.clause4_negative_witness⟩
