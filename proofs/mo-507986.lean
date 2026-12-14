import OMAStatements.S_mo_507986
import Mathlib.Tactic

namespace OMA.S_mo_507986
namespace DualProof

variable {W : WittRing} {M N : DieudonneMod W}

private theorem zero_of_double {X : Type} (z : X) (add : X → X → X) (neg : X → X)
    (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (za : ∀ a, add z a = a) (na : ∀ a, add (neg a) a = z)
    (a : X) (e : add a a = a) : a = z := by
  calc
    a = add (add (neg a) a) a := by rw [na, za]
    _ = z := by rw [assoc, e, na]

private theorem wzmul (a : W.El) : W.mul a W.zero = W.zero := by
  apply zero_of_double W.zero W.add W.neg W.add_assoc W.zero_add W.add_left_neg
  rw [← W.left_distrib, W.zero_add]

private theorem mz {f : M.El → N.El} (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) :
    f M.zero = N.zero := by
  apply zero_of_double N.zero N.add N.neg N.add_assoc N.zero_add N.add_left_neg
  rw [← hf, M.zero_add]

private theorem lz (φ : WLinForm W M) : φ.toFun M.zero = W.zero := by
  apply zero_of_double W.zero W.add W.neg W.add_assoc W.zero_add W.add_left_neg
  rw [← φ.map_add, M.zero_add]

private theorem extForm {φ ψ : WLinForm W M} (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ
  cases ψ
  congr
  exact funext h

private theorem inv_add (a b : W.El) :
    W.frobInv (W.add a b) = W.add (W.frobInv a) (W.frobInv b) := by
  apply Function.LeftInverse.injective W.frobInv_frob
  rw [W.frob_frobInv, W.frob_add, W.frob_frobInv, W.frob_frobInv]

private theorem inv_mul (a b : W.El) :
    W.frobInv (W.mul a b) = W.mul (W.frobInv a) (W.frobInv b) := by
  apply Function.LeftInverse.injective W.frobInv_frob
  rw [W.frob_frobInv, W.frob_mul, W.frob_frobInv, W.frob_frobInv]

private theorem inv_p : W.frobInv W.p = W.p := by
  rw [← W.frob_p, W.frobInv_frob, W.frob_p]

private theorem wneg_add (a b : W.El) :
    W.neg (W.add a b) = W.add (W.neg a) (W.neg b) := by
  have unique (c d : W.El) (e : W.add c d = W.zero) : c = W.neg d := by
    calc
      c = W.add c W.zero := by rw [W.add_comm c, W.zero_add]
      _ = W.add (W.add c d) (W.neg d) := by
        rw [W.add_assoc, W.add_comm d, W.add_left_neg]
      _ = W.neg d := by rw [e, W.zero_add]
  symm
  apply unique
  rw [W.add_assoc, ← W.add_assoc (W.neg b), W.add_comm (W.neg b) a,
    W.add_assoc a, W.add_left_neg, W.add_comm a, W.zero_add, W.add_left_neg]

private theorem wneg_mul (a b : W.El) : W.neg (W.mul a b) = W.mul a (W.neg b) := by
  have e : W.add (W.mul a (W.neg b)) (W.mul a b) = W.zero := by
    rw [← W.left_distrib, W.add_left_neg, wzmul]
  calc
    W.neg (W.mul a b) = W.add W.zero (W.neg (W.mul a b)) := (W.zero_add _).symm
    _ = W.mul a (W.neg b) := by
      rw [← e, W.add_assoc, W.add_comm (W.mul a b), W.add_left_neg,
        W.add_comm (W.mul a (W.neg b)), W.zero_add]

private def pull (A B : W.El → W.El) (f : M.El → N.El)
    (ha : ∀ a b, A (W.add a b) = W.add (A a) (A b))
    (hm : ∀ a b, A (W.mul a b) = W.mul (A a) (A b))
    (hab : ∀ a, A (B a) = a)
    (fa : ∀ x y, f (M.add x y) = N.add (f x) (f y))
    (fm : ∀ a x, f (M.smul a x) = N.smul (B a) (f x))
    (φ : WLinForm W N) : WLinForm W M where
  toFun x := A (φ.toFun (f x))
  map_add x y := by rw [fa, φ.map_add, ha]
  map_smul a x := by rw [fm, φ.map_smul, hm, hab]

private def dAdd (φ ψ : WLinForm W M) : WLinForm W M where
  toFun x := W.add (φ.toFun x) (ψ.toFun x)
  map_add x y := by
    simp only [φ.map_add, ψ.map_add]
    rw [W.add_assoc, ← W.add_assoc (φ.toFun y), W.add_comm (φ.toFun y),
      W.add_assoc, ← W.add_assoc (φ.toFun x)]
  map_smul a x := by rw [φ.map_smul, ψ.map_smul, W.left_distrib]

private def dSmul (a : W.El) (φ : WLinForm W M) : WLinForm W M where
  toFun x := W.mul a (φ.toFun x)
  map_add x y := by rw [φ.map_add, W.left_distrib]
  map_smul b x := by rw [φ.map_smul, ← W.mul_assoc, W.mul_comm a b, W.mul_assoc]

private def dual (M : DieudonneMod W) : DieudonneMod W where
  El := WLinForm W M
  zero :=
    { toFun := fun _ => W.zero
      map_add := fun _ _ => (W.zero_add _).symm
      map_smul := fun a _ => (wzmul a).symm }
  add := dAdd
  neg φ :=
    { toFun := fun x => W.neg (φ.toFun x)
      map_add := fun x y => by rw [φ.map_add, wneg_add]
      map_smul := fun a x => by rw [φ.map_smul, wneg_mul] }
  smul := dSmul
  add_assoc _ _ _ := extForm fun _ => W.add_assoc _ _ _
  add_comm _ _ := extForm fun _ => W.add_comm _ _
  zero_add _ := extForm fun _ => W.zero_add _
  add_left_neg _ := extForm fun _ => W.add_left_neg _
  smul_add _ _ _ := extForm fun _ => W.left_distrib _ _ _
  add_smul a b _ := extForm fun x => by
    change W.mul (W.add a b) _ = W.add (W.mul a _) (W.mul b _)
    rw [W.mul_comm (W.add a b), W.left_distrib, W.mul_comm _ a, W.mul_comm _ b]
  mul_smul _ _ _ := extForm fun _ => W.mul_assoc _ _ _
  one_smul _ := extForm fun _ => W.one_mul _
  F := pull W.frob W.frobInv M.V W.frob_add W.frob_mul W.frob_frobInv M.V_add M.V_smul
  V := pull W.frobInv W.frob M.F inv_add inv_mul W.frobInv_frob M.F_add M.F_smul
  F_add _ _ := extForm fun _ => W.frob_add _ _
  F_smul _ _ := extForm fun _ => W.frob_mul _ _
  V_add _ _ := extForm fun _ => inv_add _ _
  V_smul _ _ := extForm fun _ => inv_mul _ _
  FV_eq φ := extForm fun x => by
    change W.frob (W.frobInv (φ.toFun (M.F (M.V x)))) = W.mul W.p (φ.toFun x)
    rw [W.frob_frobInv, M.FV_eq, φ.map_smul]
  VF_eq φ := extForm fun x => by
    change W.frobInv (W.frob (φ.toFun (M.V (M.F x)))) = W.mul W.p (φ.toFun x)
    rw [W.frobInv_frob, M.VF_eq, φ.map_smul]

private def dualMap (f : DieudonneHom W M N) : DieudonneHom W (dual N) (dual M) where
  toFun := pull id id f.toFun (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    f.map_add f.map_smul
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_F φ := extForm fun x => by
    change W.frob (φ.toFun (N.V (f.toFun x))) = W.frob (φ.toFun (f.toFun (M.V x)))
    rw [f.map_V]
  map_V φ := extForm fun x => by
    change W.frobInv (φ.toFun (N.F (f.toFun x))) = W.frobInv (φ.toFun (f.toFun (M.F x)))
    rw [f.map_F]

private def makeIso (f : DieudonneHom W M N) (g : N.El → M.El)
    (gf : ∀ x, g (f.toFun x) = x) (fg : ∀ y, f.toFun (g y) = y) :
    DieudonneIso W M N where
  toHom := f
  invHom :=
    { toFun := g
      map_add := fun x y => Function.LeftInverse.injective gf (by rw [fg, f.map_add, fg, fg])
      map_smul := fun a x => Function.LeftInverse.injective gf (by rw [fg, f.map_smul, fg])
      map_F := fun x => Function.LeftInverse.injective gf (by rw [fg, f.map_F, fg])
      map_V := fun x => Function.LeftInverse.injective gf (by rw [fg, f.map_V, fg]) }
  left_inv := gf
  right_inv := fg

private def sumInl (M N : DieudonneMod W) : DieudonneHom W M (DirectSumMod W M N) where
  toFun x := (x, N.zero)
  map_add _ _ := Prod.ext rfl (N.zero_add _).symm
  map_smul a _ := Prod.ext rfl (mz (N.smul_add a)).symm
  map_F _ := Prod.ext rfl (mz N.F_add).symm
  map_V _ := Prod.ext rfl (mz N.V_add).symm

private def sumInr (M N : DieudonneMod W) : DieudonneHom W N (DirectSumMod W M N) where
  toFun y := (M.zero, y)
  map_add _ _ := Prod.ext (M.zero_add _).symm rfl
  map_smul a _ := Prod.ext (mz (M.smul_add a)).symm rfl
  map_F _ := Prod.ext (mz M.F_add).symm rfl
  map_V _ := Prod.ext (mz M.V_add).symm rfl

private def sumHom (M N : DieudonneMod W) :
    DieudonneHom W (dual (DirectSumMod W M N)) (DirectSumMod W (dual M) (dual N)) where
  toFun φ := ((dualMap (sumInl M N)).toFun φ, (dualMap (sumInr M N)).toFun φ)
  map_add x y := Prod.ext ((dualMap (sumInl M N)).map_add x y)
    ((dualMap (sumInr M N)).map_add x y)
  map_smul a x := Prod.ext ((dualMap (sumInl M N)).map_smul a x)
    ((dualMap (sumInr M N)).map_smul a x)
  map_F x := Prod.ext ((dualMap (sumInl M N)).map_F x) ((dualMap (sumInr M N)).map_F x)
  map_V x := Prod.ext ((dualMap (sumInl M N)).map_V x) ((dualMap (sumInr M N)).map_V x)

private def joinForm (φ : WLinForm W M) (ψ : WLinForm W N) :
    WLinForm W (DirectSumMod W M N) where
  toFun x := W.add (φ.toFun x.1) (ψ.toFun x.2)
  map_add x y := (dAdd (M := DirectSumMod W M N)
    { toFun := fun z => φ.toFun z.1, map_add := fun a b => φ.map_add a.1 b.1,
      map_smul := fun a z => φ.map_smul a z.1 }
    { toFun := fun z => ψ.toFun z.2, map_add := fun a b => ψ.map_add a.2 b.2,
      map_smul := fun a z => ψ.map_smul a z.2 }).map_add x y
  map_smul a x := by
    change W.add (φ.toFun (M.smul a x.1)) (ψ.toFun (N.smul a x.2)) = _
    rw [φ.map_smul, ψ.map_smul, W.left_distrib]

private def sumIso (M N : DieudonneMod W) :
    DieudonneIso W (dual (DirectSumMod W M N)) (DirectSumMod W (dual M) (dual N)) :=
  makeIso (sumHom M N) (fun u => joinForm u.1 u.2)
    (fun φ => extForm fun x => by
      change WLinForm W (DirectSumMod W M N) at φ
      change M.El × N.El at x
      change W.add (φ.toFun (x.1, N.zero)) (φ.toFun (M.zero, x.2)) = φ.toFun x
      refine (φ.map_add (x.1, N.zero) (M.zero, x.2)).symm.trans ?_
      apply congrArg φ.toFun
      change (M.add x.1 M.zero, N.add N.zero x.2) = x
      exact Prod.ext (by rw [M.add_comm, M.zero_add]) (N.zero_add _))
    (fun u => by
      change WLinForm W M × WLinForm W N at u
      exact Prod.ext
        (extForm fun x => by
          change W.add (u.1.toFun x) (u.2.toFun N.zero) = u.1.toFun x
          rw [lz, W.add_comm, W.zero_add])
        (extForm fun x => by
          change W.add (u.1.toFun M.zero) (u.2.toFun x) = u.2.toFun x
          rw [lz, W.zero_add]))

private def evalForm (x : M.El) : WLinForm W (dual M) where
  toFun φ := φ.toFun x
  map_add _ _ := rfl
  map_smul _ _ := rfl

private def evalHom (M : DieudonneMod W) : DieudonneHom W M (dual (dual M)) where
  toFun := evalForm
  map_add x y := extForm fun φ => φ.map_add x y
  map_smul a x := extForm fun φ => φ.map_smul a x
  map_F x := extForm fun φ => (W.frob_frobInv (φ.toFun (M.F x))).symm
  map_V x := extForm fun φ => (W.frobInv_frob (φ.toFun (M.V x))).symm

private def wSum (W : WittRing) : {h : Nat} → (Fin h → W.El) → W.El
  | 0, _ => W.zero
  | _ + 1, f => W.add (wSum W (fun i => f i.castSucc)) (f (Fin.last _))

private theorem formSum (φ : WLinForm W M) {h : Nat} (f : Fin h → M.El) :
    φ.toFun (modSum M f) = wSum W (fun i => φ.toFun (f i)) := by
  induction h with
  | zero => exact lz φ
  | succ h ih =>
    simp only [modSum, wSum, φ.map_add, ih]

private theorem forms_basis {h : Nat} (b : FiniteFreeBasis W M h) (φ : WLinForm W M) :
    modSum (dual M) (fun i => (dual M).smul (φ.toFun (b.basis i)) (b.coord i)) = φ := by
  apply extForm
  intro x
  change (evalForm x).toFun (modSum (dual M)
    (fun i => (dual M).smul (φ.toFun (b.basis i)) (b.coord i))) = φ.toFun x
  rw [formSum]
  conv_rhs => rw [← b.repr x, formSum]
  congr 1
  funext i
  exact (W.mul_comm _ _).trans (φ.map_smul _ _).symm

private def reflexIso {h : Nat} (b : FiniteFreeBasis W M h) :
    DieudonneIso W M (dual (dual M)) := by
  let g (ψ : WLinForm W (dual M)) :=
    modSum M (fun i => M.smul (ψ.toFun (b.coord i)) (b.basis i))
  refine makeIso (evalHom M) g b.repr ?_
  intro ψ
  apply extForm
  intro φ
  change WLinForm W (dual M) at ψ
  change WLinForm W M at φ
  change φ.toFun (g ψ) = ψ.toFun φ
  conv_rhs => rw [← forms_basis b φ]
  change φ.toFun (modSum M (fun i => M.smul (ψ.toFun (b.coord i)) (b.basis i))) = _
  rw [formSum, formSum]
  congr 1
  funext i
  rw [φ.map_smul]
  exact (W.mul_comm _ _).trans (ψ.map_smul _ _).symm

private theorem iter_right {X : Type} (f : X → X) (n : Nat) (x : X) :
    iter f (n + 1) x = iter f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private theorem iter_inverse {X : Type} (A B : X → X) (h : ∀ x, A (B x) = x)
    (n : Nat) (x : X) : iter A n (iter B n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iter_right B]
    change A (iter A n (iter B n (B x))) = x
    rw [ih, h]

private theorem iter_binary {X : Type} (f : X → X) (op : X → X → X)
    (hf : ∀ x y, f (op x y) = op (f x) (f y)) (n : Nat) (x y : X) :
    iter f n (op x y) = op (iter f n x) (iter f n y) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter, ih, hf]

private theorem iter_fixed {X : Type} (f : X → X) {x : X} (h : f x = x) (n : Nat) :
    iter f n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg f ih).trans h

private theorem frob_pow (n : Nat) : W.frob (wPow W W.p n) = wPow W W.p n := by
  induction n with
  | zero => exact W.frob_one
  | succ n ih => simp only [wPow, W.frob_mul, W.frob_p, ih]

private theorem inv_pow (n : Nat) : W.frobInv (wPow W W.p n) = wPow W W.p n := by
  exact (congrArg W.frobInv (frob_pow (W := W) n)).symm.trans (W.frobInv_frob _)

private theorem pow_add (r t : Nat) :
    wPow W W.p (r + t) = W.mul (wPow W W.p r) (wPow W W.p t) := by
  induction r with
  | zero => simpa only [Nat.zero_add, wPow] using (W.one_mul (wPow W W.p t)).symm
  | succ r ih => simp only [Nat.succ_add, wPow, ih, W.mul_assoc]

private theorem pow_cancel (hm : IsPTorsionFree W M) (r : Nat) {x y : M.El}
    (e : M.smul (wPow W W.p r) x = M.smul (wPow W W.p r) y) : x = y := by
  induction r with
  | zero => simpa only [wPow, M.one_smul] using e
  | succ r ih =>
    apply ih
    apply hm
    simpa only [wPow, M.mul_smul] using e

private theorem mixed (n : Nat) (x : M.El) :
    iter M.F n (iter M.V n x) = M.smul (wPow W W.p n) x := by
  induction n generalizing x with
  | zero => exact (M.one_smul x).symm
  | succ n ih =>
    rw [iter_right M.V]
    change M.F (iter M.F n (iter M.V n (M.V x))) = M.smul (W.mul W.p (wPow W W.p n)) x
    rw [ih, M.F_smul, frob_pow, M.FV_eq, ← M.mul_smul, W.mul_comm]

private theorem inverse_rules (B A : W.El → W.El) (f g : M.El → M.El)
    (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x) (ba : ∀ a, B (A a) = a)
    (fa : ∀ x y, f (M.add x y) = M.add (f x) (f y))
    (fm : ∀ a x, f (M.smul a x) = M.smul (B a) (f x)) :
    (∀ x y, g (M.add x y) = M.add (g x) (g y)) ∧
    (∀ a x, g (M.smul a x) = M.smul (A a) (g x)) := by
  constructor
  · intro x y
    apply Function.LeftInverse.injective gf
    rw [fg, fa, fg, fg]
  · intro a x
    apply Function.LeftInverse.injective gf
    rw [fg, fm, ba, fg]

private theorem complement {r s : Nat} (hrs : r ≤ s) (hm : IsPTorsionFree W M)
    (hs : IsFIsoclinic W M r s) : IsVIsoclinic W M (s - r) s := by
  obtain ⟨u, v, vu, uv, ha, hl, hf⟩ := hs
  obtain ⟨va, vl⟩ := inverse_rules _ _ u v vu uv
    (iter_inverse W.frob W.frobInv W.frob_frobInv s) ha hl
  refine ⟨v, u, uv, vu, va, vl, fun x => ?_⟩
  have hs' : r + (s - r) = s := by omega
  have e : M.smul (wPow W W.p r) (u (iter M.V s x)) =
      M.smul (wPow W W.p r) (M.smul (wPow W W.p (s - r)) x) := by
    calc
      _ = iter M.F s (iter M.V s x) := (hf _).symm
      _ = M.smul (wPow W W.p s) x := mixed s x
      _ = _ := by rw [← M.mul_smul, ← pow_add, hs']
  have ev := congrArg v (pow_cancel hm r e)
  rw [vu, vl, iter_fixed W.frobInv (inv_pow (s - r)) s] at ev
  exact ev

private theorem iter_pull (A : W.El → W.El) (T : M.El → M.El)
    (D : WLinForm W M → WLinForm W M)
    (h : ∀ φ x, (D φ).toFun x = A (φ.toFun (T x))) (s : Nat) (φ : WLinForm W M) (x : M.El) :
    (iter D s φ).toFun x = iter A s (φ.toFun (iter T s x)) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    rw [iter_right T]
    change (D (iter D s φ)).toFun x = A (iter A s (φ.toFun (iter T s (T x))))
    rw [h, ih]

private def Slope (M : DieudonneMod W) (B : W.El → W.El) (T : M.El → M.El) (r : Nat) : Prop :=
  ∃ (u v : M.El → M.El),
    (∀ x, v (u x) = x) ∧ (∀ x, u (v x) = x) ∧
    (∀ x y, u (M.add x y) = M.add (u x) (u y)) ∧
    (∀ a x, u (M.smul a x) = M.smul (B a) (u x)) ∧
    (∀ x, T x = M.smul (wPow W W.p r) (u x))

private theorem dual_slope (A B : W.El → W.El) (T : M.El → M.El)
    (D : (dual M).El → (dual M).El) (r : Nat)
    (aa : ∀ a b, A (W.add a b) = W.add (A a) (A b))
    (am : ∀ a b, A (W.mul a b) = W.mul (A a) (A b))
    (ba' : ∀ a b, B (W.add a b) = W.add (B a) (B b))
    (bm : ∀ a b, B (W.mul a b) = W.mul (B a) (B b))
    (ab : ∀ a, A (B a) = a) (ba : ∀ a, B (A a) = a)
    (ap : A (wPow W W.p r) = wPow W W.p r)
    (hd : ∀ φ : WLinForm W M, ∀ x, (D φ).toFun x = A (φ.toFun (T x)))
    (hs : Slope M B T r) : Slope (dual M) A D r := by
  obtain ⟨u, v, vu, uv, ua, um, hu⟩ := hs
  obtain ⟨va, vm⟩ := inverse_rules B A u v vu uv ba ua um
  refine ⟨pull A B u aa am ab ua um, pull B A v ba' bm ba va vm, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ
    exact extForm fun x => show B (A (φ.toFun (u (v x)))) = φ.toFun x by rw [ba, uv]
  · intro φ
    exact extForm fun x => show A (B (φ.toFun (v (u x)))) = φ.toFun x by rw [ab, vu]
  · intro φ ψ
    exact extForm fun x => aa (φ.toFun (u x)) (ψ.toFun (u x))
  · intro a φ
    exact extForm fun x => am a (φ.toFun (u x))
  · intro φ
    apply extForm
    intro x
    change WLinForm W M at φ
    change (D φ).toFun x = W.mul (wPow W W.p r) (A (φ.toFun (u x)))
    rw [hd, hu, φ.map_smul, am, ap]

private theorem slopes {r s : Nat} (hrs : r ≤ s) (hm : IsPTorsionFree W M)
    (hs : IsFIsoclinic W M r s) :
    IsVIsoclinic W M (s - r) s ∧ IsFIsoclinic W (dual M) (s - r) s ∧
    IsVIsoclinic W (dual M) r s := by
  have hv := complement hrs hm hs
  have ia := iter_binary W.frob W.add W.frob_add s
  have im := iter_binary W.frob W.mul W.frob_mul s
  have ja := iter_binary W.frobInv W.add inv_add s
  have jm := iter_binary W.frobInv W.mul inv_mul s
  have ij := iter_inverse W.frob W.frobInv W.frob_frobInv s
  have ji := iter_inverse W.frobInv W.frob W.frobInv_frob s
  refine ⟨hv, ?_, ?_⟩
  · exact dual_slope _ _ _ _ _ ia im ja jm ij ji
      (iter_fixed W.frob (frob_pow _) s)
      (iter_pull W.frob M.V (dual M).F (fun _ _ => rfl) s) hv
  · exact dual_slope _ _ _ _ _ ja jm ia im ji ij
      (iter_fixed W.frobInv (inv_pow _) s)
      (iter_pull W.frobInv M.F (dual M).V (fun _ _ => rfl) s) hs

end DualProof
end OMA.S_mo_507986

open OMA.S_mo_507986 OMA.S_mo_507986.DualProof in
theorem OMA.solution : type_of% @OMA.S_mo_507986.main := by
  intro W
  refine ⟨dual, (fun _ φ => φ), (fun _ φ => φ), @dualMap W,
    (fun _ _ => rfl), (fun _ _ => rfl), (fun _ _ _ => rfl),
    (fun _ _ _ => rfl), (fun _ _ _ _ _ => rfl), ?_, ?_, ?_⟩
  · intro M N
    exact ⟨sumIso M N⟩
  · intro M h b
    exact ⟨reflexIso b⟩
  · intro M r s hrs hm hs
    exact slopes hrs hm hs
