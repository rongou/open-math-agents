import OMAStatements.S_mo_309375

/-
Crux. For every k : FieldData and G : FinGroup, let B be the one-object dg
category with k-valued functions on G in degree zero, convolution as
composition and zero in every other degree. There exists an equivalence
E : GChainComplex k G ≃ DgModObj k B such that for every X : GChainComplex k G
the fiber of E X at the unique object is X.complex and for every n : Int,
a : G.Carrier → k.Carrier and x : (X.complex.mod n).Carrier the action
of a in degree n, transported along 0 + n = n, is
gSum G (X.complex.mod n) (fun g => (X.complex.mod n).smul (a g) (X.act g n x)).
The inverse sends every F : DgModObj k B to its fiber with the action of
each g : G.Carrier in each n : Int given by the action of deltaG k G g.
-/
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace OMA.S_mo_309375
noncomputable section

-- The bundled operations give the instances used for finite sums and linear maps.
private abbrev makeAddGroup (α : Type _) (z : α) (a : α → α → α) (ng : α → α)
    (assoc : ∀ x y w, a (a x y) w = a x (a y w))
    (comm : ∀ x y, a x y = a y x)
    (za : ∀ x, a z x = x) (na : ∀ x, a (ng x) x = z) : AddCommGroup α where
  zero := z
  add := a
  neg := ng
  add_assoc := assoc
  add_comm := comm
  zero_add := za
  add_zero x := (comm ..).trans (za x)
  neg_add_cancel := na
  nsmul := @nsmulRec _ ⟨z⟩ ⟨a⟩
  zsmul := @zsmulRec _ ⟨z⟩ ⟨a⟩ ⟨ng⟩ (@nsmulRec _ ⟨z⟩ ⟨a⟩)

private theorem fieldMulZero (k : FieldData) (x : k.Carrier) : k.mul x k.zero = k.zero := by
  have h : k.mul x k.zero = k.add (k.mul x k.zero) (k.mul x k.zero) := by
    simpa only [k.zero_add] using k.left_distrib x k.zero k.zero
  let _ := makeAddGroup _ k.zero k.add k.neg k.add_assoc k.add_comm k.zero_add k.add_left_neg
  exact (add_left_cancel (a := k.mul x k.zero) ((add_zero _).trans h)).symm

private instance (k : FieldData) : CommRing k.Carrier where
  __ := makeAddGroup _ k.zero k.add k.neg k.add_assoc k.add_comm k.zero_add k.add_left_neg
  one := k.one
  mul := k.mul
  mul_assoc := k.mul_assoc
  mul_comm := k.mul_comm
  one_mul := k.one_mul
  mul_one x := (k.mul_comm ..).trans (k.one_mul x)
  left_distrib := k.left_distrib
  right_distrib x y z := by
    change k.mul (k.add x y) z = _
    rw [k.mul_comm, k.left_distrib, k.mul_comm z x, k.mul_comm z y]
    rfl
  zero_mul x := (k.mul_comm _ _).trans (fieldMulZero k x)
  mul_zero := fieldMulZero k

private instance {k : FieldData} (M : KMod k) : AddCommGroup M.Carrier :=
  makeAddGroup _ M.zero M.add M.neg M.add_assoc M.add_comm M.zero_add M.add_left_neg

private instance {k : FieldData} (M : KMod k) : Module k.Carrier M.Carrier where
  smul := M.smul
  smul_add := M.smul_add
  add_smul := M.add_smul
  mul_smul := M.mul_smul
  one_smul := M.one_smul
  zero_smul x := by
    have h : M.smul k.zero x = M.add (M.smul k.zero x) (M.smul k.zero x) := by
      simpa only [k.zero_add] using M.add_smul k.zero k.zero x
    exact (add_left_cancel (a := M.smul k.zero x) ((add_zero _).trans h)).symm
  smul_zero a := by
    have h : M.smul a M.zero = M.add (M.smul a M.zero) (M.smul a M.zero) := by
      simpa only [M.zero_add] using M.smul_add a M.zero M.zero
    exact (add_left_cancel (a := M.smul a M.zero) ((add_zero _).trans h)).symm

private abbrev asMod (k : FieldData) (α : Type) [AddCommGroup α] [Module k.Carrier α] : KMod k where
  Carrier := α
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul _

private instance (G : FinGroup) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul_cancel

private instance (G : FinGroup) : Fintype G.Carrier :=
  Fintype.ofEquiv (Fin G.order) G.equivFin.symm

private theorem modFinSum_eq {k : FieldData} (M : KMod k) {n : Nat} (f : Fin n → M.Carrier) :
    modFinSum M f = ∑ i, f i := by
  induction n with
  | zero => simp [modFinSum]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, modFinSum, ih]
    rfl

private theorem fieldFinSum_eq (k : FieldData) {n : Nat} (f : Fin n → k.Carrier) :
    fieldFinSum k f = ∑ i, f i := by
  induction n with
  | zero => simp [fieldFinSum]; rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, fieldFinSum, ih]
    rfl

private theorem gSum_eq {k : FieldData} (G : FinGroup) (M : KMod k) (f : G.Carrier → M.Carrier) :
    gSum G M f = ∑ g, f g := by
  rw [gSum, modFinSum_eq]
  exact Fintype.sum_equiv G.equivFin.symm _ _ (fun _ => rfl)

private theorem gFieldSum_eq (k : FieldData) (G : FinGroup) (f : G.Carrier → k.Carrier) :
    gFieldSum k G f = ∑ g, f g := by
  rw [gFieldSum, fieldFinSum_eq]
  exact Fintype.sum_equiv G.equivFin.symm _ _ (fun _ => rfl)

private def prodGroup (G H : FinGroup) : FinGroup where
  Carrier := G.Carrier × H.Carrier
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul_cancel := inv_mul_cancel
  mul_inv_cancel := mul_inv_cancel
  order := G.order * H.order
  equivFin := (Equiv.prodCongr G.equivFin H.equivFin).trans finProdFinEquiv

private def prodSpec (G H : FinGroup) : IsProdFinGroup G H (prodGroup G H) :=
  ⟨Equiv.refl _, rfl, fun _ _ => rfl, fun _ => rfl⟩

private def lin {k : FieldData} {M N : KMod k} (f : M.Carrier → N.Carrier)
    (ha : ∀ x y, f (M.add x y) = N.add (f x) (f y))
    (hs : ∀ a x, f (M.smul a x) = N.smul a (f x)) : M.Carrier →ₗ[k.Carrier] N.Carrier :=
  ⟨⟨f, ha⟩, hs⟩

private def eps (n : Int) : Int := if n % 2 = 0 then 1 else -1

private theorem eps_add (m n : Int) : eps (m + n) = eps m * eps n := by
  unfold eps
  split_ifs <;> omega

private theorem eps_next (n : Int) : eps (n + 1) = -eps n := by
  unfold eps
  split_ifs <;> omega

private theorem sign_eq {k : FieldData} (V : KMod k) n (x : V.Carrier) :
    signAct V n x = eps n • x := by
  unfold signAct eps
  split <;> simp_all
  rfl

private def actionLin {k : FieldData} {G : FinGroup} (X : GChainComplex k G)
    (g : G.Carrier) (i : Int) : (X.complex.mod i).Carrier →ₗ[k.Carrier] (X.complex.mod i).Carrier :=
  lin (X.act g i) (X.act_add g i) (X.act_smul g i)

section Algebra
variable {k : FieldData} {G : FinGroup}

private def conv (a b : G.Carrier → k.Carrier) (g : G.Carrier) : k.Carrier :=
  ∑ x, a x * b (x⁻¹ * g)

private theorem conv_eq (a b : G.Carrier → k.Carrier) :
    conv a b = gAlgMul k G a b := by
  funext g
  rw [gAlgMul, gFieldSum_eq]
  rfl

-- Reindex the inner sum by left translation. The order x * y also
-- works for noncommutative groups and determines the order of composition.
private theorem conv_act {M : Type} [AddCommGroup M] [Module k.Carrier M]
    (a b : G.Carrier → k.Carrier) (v : G.Carrier → M) :
    ∑ z, conv a b z • v z = ∑ x, ∑ y, (a x * b y) • v (x * y) := by
  simp only [conv, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft x)
  intro y
  simp

private theorem conv_assoc (a b c : G.Carrier → k.Carrier) :
    conv (conv a b) c = conv a (conv b c) := by
  funext g
  change ∑ z, conv a b z • c (z⁻¹ * g) = ∑ x, a x * conv b c (x⁻¹ * g)
  rw [conv_act a b (fun z => c (z⁻¹ * g))]
  simp only [conv, Finset.mul_sum, smul_eq_mul, mul_inv_rev, mul_assoc]

private theorem delta_apply (k : FieldData) (G : FinGroup) (g x : G.Carrier) [Decidable (x = g)] :
    deltaG k G g x = if x = g then 1 else 0 := by
  unfold deltaG
  split_ifs with h e e
  · rfl
  · exact False.elim (e (G.equivFin.injective h))
  · exact False.elim (h (congrArg _ e))
  · rfl

private theorem conv_delta (a : G.Carrier → k.Carrier) (g x : G.Carrier) :
    conv (deltaG k G g) a x = a (g⁻¹ * x) := by
  classical
  simp [conv, delta_apply, ite_mul]

private theorem delta_conv_delta (g h : G.Carrier) :
    conv (deltaG k G g) (deltaG k G h) = deltaG k G (g * h) := by
  classical
  funext x
  rw [conv_delta]
  simp [delta_apply, inv_mul_eq_iff_eq_mul]

private theorem conv_unit (a : G.Carrier → k.Carrier) :
    conv a (deltaG k G 1) = a := by
  classical
  funext x
  simp [conv, delta_apply, inv_mul_eq_one, mul_ite]

private theorem delta_sum (a : G.Carrier → k.Carrier) :
    ∑ g, a g • deltaG k G g = a := by
  classical
  funext x
  simp [Finset.sum_apply, delta_apply, mul_ite]

-- Each degree is a submodule of the same space of coefficient functions.
-- Off degree zero the only allowed function is zero. This makes convolution
-- a single operation in every bidegree, including pairs with m + n = 0.
private def coeffSpace (k : FieldData) (G : FinGroup) (m : Int) :
    Submodule k.Carrier (G.Carrier → k.Carrier) where
  carrier := {f | m ≠ 0 → f = 0}
  zero_mem' _ := rfl
  add_mem' := by
    intro a b ha hb h
    rw [ha h, hb h, add_zero]
  smul_mem' := by
    intro c a ha h
    rw [ha h, smul_zero]

private abbrev Piece (k : FieldData) (G : FinGroup) (m : Int) := ↥(coeffSpace k G m)

private def atZero (a : G.Carrier → k.Carrier) : Piece k G 0 :=
  ⟨a, fun h => False.elim (h rfl)⟩

private theorem nonzero_piece {m : Int} (h : m ≠ 0) (a : Piece k G m) : a = 0 :=
  Subtype.ext (a.property h)

private theorem shift_piece {m n : Int} (e : m = n) (a : Piece k G m) :
    (shift (C := Piece k G) e a).val = a.val := by cases e; rfl

private def combine {m n : Int} (a : Piece k G m) (b : Piece k G n) : Piece k G (m+n) :=
  ⟨conv a.val b.val, by
    intro h
    by_cases e : m = 0
    · have hn : n ≠ 0 := by omega
      rw [b.property hn]
      funext x
      simp [conv]
    · rw [a.property e]
      funext x
      simp [conv]⟩

private abbrev algebraComplex (k : FieldData) (G : FinGroup) : ChainComplex k where
  mod m := asMod k (Piece k G m)
  d _ _ := 0
  d_add _ _ _ := (zero_add _).symm
  d_smul _ _ _ := (smul_zero _).symm
  d_sq _ _ := rfl

private theorem shZero (C : ChainComplex k) {i j : Int} (h : i = j) :
    shift (C := fun d => (C.mod d).Carrier) h (C.mod i).zero = (C.mod j).zero := by
  cases h
  rfl

private theorem signZero (M : KMod k) (m : Int) : signAct M m M.zero = M.zero := by
  rw [sign_eq]
  exact smul_zero _

private theorem combine_zero {m n : Int} (a : Piece k G m) :
    combine a (0 : Piece k G n) = 0 := by
  apply Subtype.ext
  funext x
  change conv a.val 0 x = 0
  simp [conv]

private theorem zero_combine {m n : Int} (a : Piece k G n) :
    combine (0 : Piece k G m) a = 0 := by
  apply Subtype.ext
  funext x
  change conv 0 a.val x = 0
  simp [conv]

private abbrev bg (k : FieldData) (G : FinGroup) : DgCategory.{0} k where
  Obj := PUnit
  Hom _ _ := algebraComplex k G
  id _ := atZero (deltaG k G 1)
  comp _ _ := combine
  comp_add_left m n a b c := by
    apply Subtype.ext
    funext x
    change conv (a.val + b.val) c.val x = conv a.val c.val x + conv b.val c.val x
    simp [conv, add_mul, Finset.sum_add_distrib]
  comp_add_right m n a b c := by
    apply Subtype.ext
    funext x
    change conv a.val (b.val + c.val) x = conv a.val b.val x + conv a.val c.val x
    simp [conv, mul_add, Finset.sum_add_distrib]
  comp_smul_left m n s a b := by
    apply Subtype.ext
    funext x
    change conv (s • a.val) b.val x = s * conv a.val b.val x
    simp [conv, Finset.mul_sum, mul_assoc]
  comp_smul_right m n s a b := by
    apply Subtype.ext
    funext x
    change conv a.val (s • b.val) x = s * conv a.val b.val x
    simp [conv, Finset.mul_sum, mul_left_comm]
  id_comp n a := by
    apply Subtype.ext
    rw [shift_piece]
    funext x
    change conv (deltaG k G 1) a.val x = a.val x
    rw [conv_delta, inv_one, one_mul]
  comp_id n a := by
    apply Subtype.ext
    rw [shift_piece]
    exact conv_unit a.val
  comp_assoc m n r a b c := by
    apply Subtype.ext
    rw [shift_piece]
    exact conv_assoc a.val b.val c.val
  d_id _ := rfl
  leibniz m n a b := by
    rw [zero_combine, combine_zero]
    rw [shZero (algebraComplex k G), shZero (algebraComplex k G), signZero]
    exact (zero_add _).symm

private abbrev bgSpec (k : FieldData) (G : FinGroup) : IsBG k G (bg k G) where
  objEquiv := Equiv.refl _
  hom0Equiv := ⟨Subtype.val, atZero, fun _ => rfl, fun _ => rfl⟩
  hom_ne0 _ hn := ⟨fun _ => PUnit.unit, fun _ => 0,
    fun a => (nonzero_piece hn a).symm, fun _ => rfl⟩
  hom0_add _ _ := rfl
  hom0_id := rfl
  hom0_mul a b := conv_eq a.val b.val

end Algebra

section Extension
variable {k : FieldData} {G : FinGroup}

private abbrev V (C : ChainComplex k) (i : Int) := (C.mod i).Carrier

private abbrev tr (C : ChainComplex k) {i j : Int} (h : i = j) (x : V C i) : V C j :=
  shift (C := V C) h x

private theorem tr_tr (C : ChainComplex k) {i j l : Int} (h : i = j) (q : j = l) (x : V C i) :
    tr C q (tr C h x) = tr C (h.trans q) x := by cases h; cases q; rfl

private theorem trZ (C : ChainComplex k) {i j : Int} (h : i = j) :
    tr C h 0 = (C.mod j).zero := by cases h; rfl

private theorem tr_same (C : ChainComplex k) {i : Int} (h : i = i) (x : V C i) :
    tr C h x = x := rfl

private theorem tr_add (C : ChainComplex k) {i j : Int} (h : i = j) (x y : V C i) :
    tr C h (x + y) = tr C h x + tr C h y := by cases h; rfl

private theorem tr_smul (C : ChainComplex k) {i j : Int} (h : i = j) (a : k.Carrier) (x : V C i) :
    tr C h (a • x) = a • tr C h x := by cases h; rfl

private theorem tr_d (C : ChainComplex k) {i j : Int} (h : i = j) (x : V C i) :
    C.d j (tr C h x) = tr C (congrArg (· + 1) h) (C.d i x) := by cases h; rfl

private theorem tr_nat (C D : ChainComplex k) (f : ∀ i, V C i → V D i) {i j : Int}
    (e : i = j) (x : V C i) : f j (tr C e x) = tr D e (f i x) := by cases e; rfl

-- Linear extension of the action of group elements to the group algebra.
private def linearAct (X : GChainComplex k G) (a : G.Carrier → k.Carrier) (i : Int)
    (x : V X.complex i) : V X.complex i := ∑ g, a g • actionLin X g i x

private theorem linearAct_add (X : GChainComplex k G) (a b : G.Carrier → k.Carrier) i x :
    linearAct X (a+b) i x = linearAct X a i x + linearAct X b i x := by
  simp [linearAct, add_smul, Finset.sum_add_distrib]

private theorem linearAct_add' (X : GChainComplex k G) (a : G.Carrier → k.Carrier) i x y :
    linearAct X a i (x+y) = linearAct X a i x + linearAct X a i y := by
  simp [linearAct, smul_add, Finset.sum_add_distrib]

private theorem linearAct_smul (X : GChainComplex k G) (c : k.Carrier) (a : G.Carrier → k.Carrier) i x :
    linearAct X (c • a) i x = c • linearAct X a i x := by
  simp [linearAct, mul_smul, Finset.smul_sum]

private theorem linearAct_smul' (X : GChainComplex k G) (c : k.Carrier) (a : G.Carrier → k.Carrier) i x :
    linearAct X a i (c • x) = c • linearAct X a i x := by
  simp only [linearAct, map_smul, Finset.smul_sum, smul_comm c]

private theorem linearAct_zero (X : GChainComplex k G) i x : linearAct X 0 i x = 0 := by simp [linearAct]

private theorem linearAct_delta (X : GChainComplex k G) (g : G.Carrier) i x :
    linearAct X (deltaG k G g) i x = X.act g i x := by
  classical
  simp [linearAct, delta_apply, ite_smul]
  rfl

private theorem linearAct_comp (X : GChainComplex k G) (a b : G.Carrier → k.Carrier) i x :
    linearAct X (conv a b) i x = linearAct X a i (linearAct X b i x) := by
  unfold linearAct
  rw [conv_act a b (fun g => actionLin X g i x)]
  simp only [map_sum, map_smul, Finset.smul_sum, mul_smul]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  exact congrArg (fun z : V X.complex i => a g • b h • z) (X.act_mul g h i x)

private theorem linearAct_d (X : GChainComplex k G) (a : G.Carrier → k.Carrier) i x :
    X.complex.d i (linearAct X a i x) = linearAct X a (i+1) (X.complex.d i x) := by
  let d := lin (X.complex.d i) (X.complex.d_add i) (X.complex.d_smul i)
  change d _ = _
  simp only [linearAct, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (fun z : V X.complex (i+1) => a g • z) (X.act_d g i x).symm

private def extendAct (X : GChainComplex k G) (m i : Int) (a : Piece k G m)
    (x : V X.complex i) : V X.complex (m+i) :=
  if h : m = 0 then tr X.complex (by omega : i = m + i) (linearAct X a.val i x) else 0

private theorem ex0 (X : GChainComplex k G) (i : Int) (a : Piece k G 0) x :
    extendAct X 0 i a x = tr X.complex (Int.zero_add i).symm (linearAct X a.val i x) := by
  unfold extendAct
  rw [dif_pos rfl]

private theorem exZero (X : GChainComplex k G) (m i : Int) x : extendAct X m i 0 x = 0 := by
  by_cases h : m = 0
  · subst m
    rw [ex0]
    change tr X.complex _ (linearAct X 0 i x) = _
    rw [linearAct_zero]
    exact shZero X.complex _
  · simp [extendAct, h]

private theorem exZero' (X : GChainComplex k G) (m i : Int) (a : Piece k G m) :
    extendAct X m i a 0 = 0 := by
  by_cases h : m = 0
  · subst m
    rw [ex0]
    simp only [linearAct, map_zero, smul_zero, Finset.sum_const_zero]
    exact shZero X.complex _
  · simp [extendAct, h]

private theorem exComp (X : GChainComplex k G) (m n r : Int)
    (a : Piece k G m) (b : Piece k G n) x :
    tr X.complex (Int.add_assoc m n r) (extendAct X (m+n) r (combine a b) x) =
      extendAct X m (n+r) a (extendAct X n r b x) := by
  by_cases hm : m = 0
  · subst m
    by_cases hn : n = 0
    · subst n
      change tr X.complex _ (extendAct X 0 r (combine a b) x) = _
      rw [ex0, ex0, ex0, tr_nat X.complex X.complex (linearAct X a.val), tr_tr, tr_tr]
      exact congrArg (tr X.complex _) (linearAct_comp X a.val b.val r x)
    · rw [nonzero_piece hn b, combine_zero, exZero, exZero, exZero']
      exact shZero X.complex _
  · rw [nonzero_piece hm a, zero_combine, exZero, exZero]
    exact shZero X.complex _

private theorem exDiff (X : GChainComplex k G) (m i : Int) (a : Piece k G m) x :
    X.complex.d (m+i) (extendAct X m i a x) =
      signAct (X.complex.mod (m+i+1)) m
        (tr X.complex (Int.add_assoc m i 1).symm (extendAct X m (i+1) a (X.complex.d i x))) := by
  by_cases h : m = 0
  · subst m
    rw [ex0, ex0, tr_d, tr_tr, linearAct_d]
    rfl
  · rw [nonzero_piece h a, exZero, exZero]
    rw [trZ, signZero]
    exact (lin (X.complex.d (m+i)) (X.complex.d_add _) (X.complex.d_smul _)).map_zero

private abbrev extend (X : GChainComplex k G) : DgModObj k (bg k G) where
  fiber _ := X.complex
  act := extendAct X
  act_add_left m i a b x := by
    change extendAct X m i (a+b) x = extendAct X m i a x + extendAct X m i b x
    by_cases h : m = 0
    · subst m
      rw [ex0, ex0, ex0, Submodule.coe_add, linearAct_add, tr_add]
    · simp [extendAct, h]
  act_add_right m i a x y := by
    change extendAct X m i a (x+y) = extendAct X m i a x + extendAct X m i a y
    by_cases h : m = 0
    · subst m
      rw [ex0, ex0, ex0, linearAct_add', tr_add]
    · simp [extendAct, h]
  act_smul_left m i c a x := by
    change extendAct X m i (c • a) x = c • extendAct X m i a x
    by_cases h : m = 0
    · subst m
      rw [ex0, ex0, Submodule.coe_smul_of_tower, linearAct_smul, tr_smul]
    · simp [extendAct, h]
  act_smul_right m i c a x := by
    change extendAct X m i a (c • x) = c • extendAct X m i a x
    by_cases h : m = 0
    · subst m
      rw [ex0, ex0, linearAct_smul', tr_smul]
    · simp [extendAct, h]
  act_id i x := by
    change tr X.complex (Int.zero_add i) (extendAct X 0 i (atZero (deltaG k G G.one)) x) = x
    rw [ex0, tr_tr, tr_same]
    exact (linearAct_delta X G.one i x).trans (X.act_one i x)
  act_comp := exComp X
  act_leibniz m i a x := by
    erw [exZero, shZero X.complex, KMod.zero_add]
    exact exDiff X m i a x

end Extension

section Restriction
variable {k : FieldData} {G : FinGroup}

private abbrev Fib (F : DgModObj k (bg k G)) := F.fiber PUnit.unit

private abbrev fiberAct (F : DgModObj k (bg k G)) (m i : Int) :
    Piece k G m → V (Fib F) i → V (Fib F) (m+i) :=
  F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) m i

private theorem fiberAct_zero (F : DgModObj k (bg k G)) m i x : fiberAct F m i 0 x = 0 := by
  let L : Piece k G m →ₗ[k.Carrier] V (Fib F) (m+i) :=
    { toFun := fun a => fiberAct F m i a x
      map_add' := fun a b => F.act_add_left (b₁ := PUnit.unit) (b₂ := PUnit.unit) m i a b x
      map_smul' := fun c a => F.act_smul_left (b₁ := PUnit.unit) (b₂ := PUnit.unit) m i c a x }
  exact L.map_zero

private def ordAct (F : DgModObj k (bg k G)) (a : G.Carrier → k.Carrier) (i : Int) (x : V (Fib F) i) :
    V (Fib F) i := tr (Fib F) (Int.zero_add i) (fiberAct F 0 i (atZero a) x)

private theorem ordAdd (F : DgModObj k (bg k G)) (a : G.Carrier → k.Carrier) i x y :
    ordAct F a i (x+y) = ordAct F a i x + ordAct F a i y := by
  unfold ordAct
  rw [← tr_add]
  exact congrArg (tr (Fib F) _) (F.act_add_right (b₁ := PUnit.unit) (b₂ := PUnit.unit) _ _ (atZero a) x y)

private theorem ordSmul (F : DgModObj k (bg k G)) (a : G.Carrier → k.Carrier) i (c : k.Carrier) x :
    ordAct F a i (c • x) = c • ordAct F a i x := by
  unfold ordAct
  rw [← tr_smul]
  exact congrArg (tr (Fib F) _) (F.act_smul_right (b₁ := PUnit.unit) (b₂ := PUnit.unit) _ _ c (atZero a) x)

private def ordLin (F : DgModObj k (bg k G)) i (x : V (Fib F) i) :
    (G.Carrier → k.Carrier) →ₗ[k.Carrier] V (Fib F) i where
  toFun a := ordAct F a i x
  map_add' a b := by
    unfold ordAct
    rw [← tr_add]
    exact congrArg (tr (Fib F) _) (F.act_add_left (b₁ := PUnit.unit) (b₂ := PUnit.unit) _ _
      (atZero a) (atZero b) x)
  map_smul' c a := by
    change ordAct F (c • a) i x = c • ordAct F a i x
    unfold ordAct
    rw [← tr_smul]
    exact congrArg (tr (Fib F) _) (F.act_smul_left (b₁ := PUnit.unit) (b₂ := PUnit.unit) _ _
      c (atZero a) x)

private theorem ordMul (F : DgModObj k (bg k G)) (a b : G.Carrier → k.Carrier) i x :
    ordAct F (conv a b) i x = ordAct F a i (ordAct F b i x) := by
  have h := F.act_comp (b₁ := PUnit.unit) (b₂ := PUnit.unit) (b₃ := PUnit.unit)
    0 0 i (atZero a) (atZero b) x
  change tr (Fib F) (Int.add_assoc 0 0 i) (fiberAct F 0 i (atZero (conv a b)) x) =
    fiberAct F 0 (0+i) (atZero a) (fiberAct F 0 i (atZero b) x) at h
  change _ = ordAct F a i (tr (Fib F) (Int.zero_add i) (fiberAct F 0 i (atZero b) x))
  rw [tr_nat (Fib F) (Fib F) (ordAct F a)]
  unfold ordAct
  rw [← h, tr_tr, tr_tr]

private theorem ordD (F : DgModObj k (bg k G)) (a : G.Carrier → k.Carrier) i x :
    ordAct F a (i+1) ((Fib F).d i x) = (Fib F).d i (ordAct F a i x) := by
  have h := F.act_leibniz (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 i (atZero a) x
  change (Fib F).d (0+i) (fiberAct F 0 i (atZero a) x) =
    ((Fib F).mod (0+i+1)).add
      (tr (Fib F) (Int.add_right_comm 0 1 i) (fiberAct F (0+1) i 0 x))
      (tr (Fib F) (Int.add_assoc 0 i 1).symm (fiberAct F 0 (i+1) (atZero a) ((Fib F).d i x))) at h
  rw [fiberAct_zero, trZ, KMod.zero_add] at h
  unfold ordAct
  rw [tr_d, h, tr_tr]

private abbrev restrictG (F : DgModObj k (bg k G)) : GChainComplex k G where
  complex := Fib F
  act g := ordAct F (deltaG k G g)
  act_add _ := ordAdd F _
  act_smul _ := ordSmul F _
  act_d _ := ordD F _
  act_one i x := F.act_id (b := PUnit.unit) i x
  act_mul g h i x := by
    change ordAct F (deltaG k G (g * h)) i x = _
    rw [← delta_conv_delta, ordMul]

private theorem ord_extend (X : GChainComplex k G) (a : G.Carrier → k.Carrier) i x :
    ordAct (extend X) a i x = linearAct X a i x := by
  change tr X.complex (Int.zero_add i) (extendAct X 0 i (atZero a) x) = _
  rw [ex0, tr_tr, tr_same]
  rfl

-- The expansion in delta functions proves the inverse law for an arbitrary
-- module. Linearity in the algebra variable is encoded by ordLin.
private theorem linearAct_restrict (F : DgModObj k (bg k G)) (a : G.Carrier → k.Carrier) i x :
    linearAct (restrictG F) a i x = ordAct F a i x := by
  have h := congrArg (ordLin F i x) (delta_sum a)
  simp only [map_sum, map_smul] at h
  exact h

private theorem obj_eq {X Y : GChainComplex k G} (h : X.complex = Y.complex)
    (e : HEq X.act Y.act) : X = Y := by
  cases X
  cases Y
  cases h
  cases e
  rfl

private theorem mod_eq {F A : DgModObj k (bg k G)} (h : F.fiber = A.fiber)
    (e : HEq (@F.act) (@A.act)) : F = A := by
  cases F
  cases A
  cases h
  cases e
  rfl

private theorem restrict_extend (X : GChainComplex k G) : restrictG (extend X) = X := by
  refine obj_eq ?_ ?_
  · rfl
  apply heq_of_eq
  funext g i x
  exact (ord_extend X (deltaG k G g) i x).trans (linearAct_delta X g i x)

private theorem extend_restrict (F : DgModObj k (bg k G)) : extend (restrictG F) = F := by
  refine mod_eq ?_ ?_
  · rfl
  apply heq_of_eq
  funext b c m i a x
  cases b
  cases c
  change extendAct (restrictG F) m i a x = fiberAct F m i a x
  by_cases hm : m = 0
  · subst m
    rw [ex0, linearAct_restrict]
    change tr (Fib F) _ (tr (Fib F) _ (fiberAct F 0 i a x)) = _
    rw [tr_tr, tr_same]
  · rw [nonzero_piece hm a, exZero, fiberAct_zero]

private abbrev objEquivalence (k : FieldData) (G : FinGroup) :
    GChainComplex k G ≃ DgModObj k (bg k G) :=
  ⟨extend, restrictG, restrict_extend, extend_restrict⟩

end Restriction

-- In degree zero the Koszul sign is one. In every other degree
-- the acting morphism is zero, so graded naturality is equivariance.
section Morphisms
variable {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G} {n : Int}

private theorem mapLa (f : GHomMap X Y n) (a : G.Carrier → k.Carrier) i x :
    f.toFun i (linearAct X a i x) = linearAct Y a (i+n) (f.toFun i x) := by
  let L := lin (f.toFun i) (f.map_add i) (f.map_smul i)
  change L (linearAct X a i x) = _
  simp only [linearAct, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (fun z : V Y.complex (i+n) => a g • z) (f.map_act g i x)

private theorem mapTr (C D : ChainComplex k) (n : Int) (f : ∀ i, V C i → V D (i+n))
    {i j : Int} (e : i = j) (x : V C i) :
    f j (tr C e x) = tr D (congrArg (· + n) e) (f i x) := by cases e; rfl

private theorem mapEx (f : GHomMap X Y n) (m i : Int) (a : Piece k G m) x :
    f.toFun (m+i) (extendAct X m i a x) =
      signAct (Y.complex.mod (m+i+n)) (n*m)
        (tr Y.complex (Int.add_assoc m i n).symm
          (extendAct Y m (i+n) a (f.toFun i x))) := by
  by_cases h : m = 0
  · subst m
    rw [ex0, ex0, mapTr X.complex Y.complex n f.toFun, mapLa, tr_tr, Int.mul_zero]
    rfl
  · rw [nonzero_piece h a, exZero, exZero, trZ, signZero]
    exact (lin (f.toFun (m+i)) (f.map_add _) (f.map_smul _)).map_zero

private def extendHom (f : GHomMap X Y n) : DgModHom (extend X) (extend Y) n where
  toFun _ := f.toFun
  map_add _ := f.map_add
  map_smul _ := f.map_smul
  map_act := mapEx f

private theorem recoverAct (f : DgModHom (extend X) (extend Y) n) (g : G.Carrier) i x :
    f.toFun PUnit.unit i (X.act g i x) =
      Y.act g (i+n) (f.toFun PUnit.unit i x) := by
  have h := f.map_act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 i (atZero (deltaG k G g)) x
  rw [Int.mul_zero] at h
  let L : ∀ j, V X.complex j → V Y.complex (j+n) := f.toFun PUnit.unit
  change L (0+i) (extendAct X 0 i (atZero (deltaG k G g)) x) =
    tr Y.complex (Int.add_assoc 0 i n).symm
      (extendAct Y 0 (i+n) (atZero (deltaG k G g)) (L i x)) at h
  rw [ex0, ex0, mapTr X.complex Y.complex n L, tr_tr] at h
  have e := congrArg (tr Y.complex (by omega : 0+i+n = i+n)) h
  rw [tr_tr, tr_tr, tr_same, tr_same] at e
  change L i (linearAct X (deltaG k G g) i x) = linearAct Y (deltaG k G g) (i+n) (L i x) at e
  rw [linearAct_delta, linearAct_delta] at e
  exact e

private def restrictHom (f : DgModHom (extend X) (extend Y) n) : GHomMap X Y n where
  toFun := f.toFun PUnit.unit
  map_add := f.map_add PUnit.unit
  map_smul := f.map_smul PUnit.unit
  map_act := recoverAct f

private def homEquivalence (X Y : GChainComplex k G) (n : Int) :
    GHomMap X Y n ≃ DgModHom (extend X) (extend Y) n where
  toFun := extendHom
  invFun := restrictHom
  left_inv f := by cases f; rfl
  right_inv f := by cases f; rfl

end Morphisms

section HomComplex

private def differential {k : FieldData} (C : ChainComplex k) {i j : Int} (h : i + 1 = j) :
    (C.mod i).Carrier →ₗ[k.Carrier] (C.mod j).Carrier :=
  h ▸ lin (C.d i) (C.d_add i) (C.d_smul i)

private theorem differential_val {k : FieldData} (C : ChainComplex k) {i j : Int}
    (h : i + 1 = j) (x : (C.mod i).Carrier) :
    differential C h x = shift (C := fun d => (C.mod d).Carrier) h (C.d i x) := by
  cases h
  rfl

private theorem differential_sq {k : FieldData} (C : ChainComplex k) {i j l : Int}
    (h : i + 1 = j) (h' : j + 1 = l) (x : (C.mod i).Carrier) :
    differential C h' (differential C h x) = 0 := by
  cases h
  cases h'
  exact C.d_sq i x

private theorem differential_act {k : FieldData} {G : FinGroup} (X : GChainComplex k G)
    (g : G.Carrier) {i j : Int} (h : i + 1 = j) (x : (X.complex.mod i).Carrier) :
    differential X.complex h (actionLin X g i x) =
      actionLin X g j (differential X.complex h x) := by
  cases h
  exact (X.act_d g i x).symm

-- An evaluation takes both a source and a target degree. The equality
-- relating them lets us choose the same intermediate degree on both sides
-- of a composition. PLift puts this index in Type for the Pi module instance.
private abbrev MapFamily {k : FieldData} {G : FinGroup} (X Y : GChainComplex k G) (n : Int) :=
  ∀ i j : Int, PLift (i + n = j) → (X.complex.mod i).Carrier →ₗ[k.Carrier] (Y.complex.mod j).Carrier

private def equivariant {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G} {n : Int}
    (f : MapFamily X Y n) : Prop :=
  ∀ i j (h : i + n = j) g x, f i j ⟨h⟩ (actionLin X g i x) = actionLin Y g j (f i j ⟨h⟩ x)

private def gmSub {k : FieldData} {G : FinGroup} (X Y : GChainComplex k G) (n : Int) :
    Submodule k.Carrier (MapFamily X Y n) where
  carrier := { f | equivariant f }
  zero_mem' := by intro i j h g x; simp
  add_mem' := by
    intro a b ha hb i j h g x
    change equivariant a at ha
    change equivariant b at hb
    change a i j ⟨h⟩ _ + b i j ⟨h⟩ _ = _
    rw [ha, hb]
    exact ((actionLin Y g j).map_add ..).symm
  smul_mem' := by
    intro c f hf i j h g x
    change equivariant f at hf
    change c • f i j ⟨h⟩ _ = _
    rw [hf]
    exact ((actionLin Y g j).map_smul ..).symm

private abbrev GradedMap {k : FieldData} {G : FinGroup} (X Y : GChainComplex k G) (n : Int) :=
  ↥(gmSub X Y n)

private abbrev ev {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G}
    {n i j : Int} (f : GradedMap X Y n) (h : i + n = j) :
    (X.complex.mod i).Carrier →ₗ[k.Carrier] (Y.complex.mod j).Carrier :=
  f.val i j ⟨h⟩

private theorem ev_act {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G}
    {n i j : Int} (f : GradedMap X Y n) (h : i + n = j) g x :
    ev f h (actionLin X g i x) = actionLin Y g j (ev f h x) :=
  f.property i j h g x

private theorem gm_ext {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G}
    {n : Int} {f g : GradedMap X Y n} (h : ∀ i j (e : i + n = j) x, ev f e x = ev g e x) : f = g := by
  apply Subtype.ext
  funext i j e
  cases e with
  | up e => exact LinearMap.ext (h i j e)

private theorem ev_grade {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G}
    {m n i j : Int} (p : m = n) (f : GradedMap X Y m) (q : i + n = j) x :
    ev (shift (C := GradedMap X Y) p f) q x = ev f (by omega : i + m = j) x := by
  cases p
  rfl

private theorem ev_out {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G}
    {n i j l : Int} (f : GradedMap X Y n) (p : i + n = j) (q : j = l) x :
    shift (C := fun d => (Y.complex.mod d).Carrier) q (ev f p x) = ev f (p.trans q) x := by
  cases q
  rfl

private def gmId {k : FieldData} {G : FinGroup} (X : GChainComplex k G) : GradedMap X X 0 :=
  ⟨fun i j ⟨h⟩ => (Int.add_zero i ▸ h : i = j) ▸ LinearMap.id, by
    intro i j h g x
    have e : i = j := by omega
    cases e
    rfl⟩

private theorem ev_id {k : FieldData} {G : FinGroup} {X : GChainComplex k G}
    {i j : Int} (p : i + 0 = j) x :
    ev (gmId X) p x = shift (C := fun d => (X.complex.mod d).Carrier) (by omega : i = j) x := by
  have e : i = j := by omega
  cases e
  rfl

private def gmComp {k : FieldData} {G : FinGroup} {X Y Z : GChainComplex k G}
    {m n : Int} (f : GradedMap Y Z m) (g : GradedMap X Y n) : GradedMap X Z (m + n) :=
  ⟨fun i j ⟨p⟩ => (ev f (by omega : (i + n) + m = j)).comp (ev g rfl), by
    intro i j p a x
    change ev f _ (ev g rfl (actionLin X a i x)) = actionLin Z a j (ev f _ (ev g rfl x))
    rw [ev_act, ev_act]⟩

private theorem ev_comp {k : FieldData} {G : FinGroup} {X Y Z : GChainComplex k G}
    {m n i j l : Int} (f : GradedMap Y Z m) (g : GradedMap X Y n) (p : i + (m + n) = j)
    (q : i + n = l) x :
    ev (gmComp f g) p x = ev f (by omega : l + m = j) (ev g q x) := by
  cases q
  rfl

-- The differential on a map of degree n is d ∘ f − (−1)^n f ∘ d.
private def gmDiff {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G}
    {n : Int} (f : GradedMap X Y n) : GradedMap X Y (n + 1) :=
  ⟨fun i j ⟨h⟩ => (differential Y.complex (by omega : (i + n) + 1 = j)).comp (ev f rfl) -
    eps n • (ev f (by omega : (i + 1) + n = j)).comp (differential X.complex rfl), by
    intro i j p g x
    change differential Y.complex _ (ev f rfl (actionLin X g i x)) -
      eps n • ev f _ (differential X.complex rfl (actionLin X g i x)) =
      actionLin Y g j (differential Y.complex _ (ev f rfl x) -
        eps n • ev f _ (differential X.complex rfl x))
    rw [ev_act, differential_act, differential_act, ev_act, map_sub, map_zsmul]⟩

private theorem ev_diff {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G}
    {n i j l : Int} (f : GradedMap X Y n) (p : i + (n + 1) = j) (q : i + n = l) x :
    ev (gmDiff f) p x =
      differential Y.complex (by omega : l + 1 = j) (ev f q x) -
        eps n • ev f (by omega : (i + 1) + n = j) (differential X.complex rfl x) := by
  cases q
  rfl

private theorem ev_add {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G}
    {n i j : Int} (f g : GradedMap X Y n) (h : i + n = j) x :
    ev (f + g) h x = ev f h x + ev g h x := rfl

private theorem ev_smul {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G}
    {n i j : Int} (a : k.Carrier) (f : GradedMap X Y n) (h : i + n = j) x :
    ev (a • f) h x = a • ev f h x := rfl

private theorem ev_sign {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G}
    {n i j : Int} (m : Int) (f : GradedMap X Y n) (h : i + n = j) x :
    ev (signAct (asMod k (GradedMap X Y n)) m f) h x = eps m • ev f h x := by
  unfold signAct eps
  split <;> simp_all
  rfl

private abbrev gmComplex {k : FieldData} {G : FinGroup} (X Y : GChainComplex k G) : ChainComplex k where
  mod n := asMod k (GradedMap X Y n)
  d _ := gmDiff
  d_add n f g := by
    apply gm_ext
    intro i j h x
    rw [ev_diff _ h rfl]
    simp only [ev_add, ev_diff _ _ rfl, map_add, smul_add]
    abel
  d_smul n a f := by
    apply gm_ext
    intro i j h x
    rw [ev_diff _ h rfl]
    simp only [ev_smul, ev_diff _ _ rfl, map_smul, smul_sub, smul_comm (eps n) a]
  d_sq n f := by
    apply gm_ext
    intro i j h x
    rw [ev_diff (gmDiff f) h (show i + (n + 1) = (i + n) + 1 by omega)]
    rw [ev_diff f (by omega : i + (n + 1) = (i + n) + 1) rfl]
    rw [ev_diff f (by omega : (i + 1) + (n + 1) = j)
      (show (i + 1) + n = (i + n) + 1 by omega)]
    simp only [map_sub, map_zsmul, differential_sq, map_zero, smul_zero, sub_zero, eps_next,
      neg_smul, zero_sub, sub_neg_eq_add, neg_add_cancel]
    rfl

private abbrev chainCat (k : FieldData) (G : FinGroup) : DgCategory.{1} k where
  Obj := GChainComplex k G
  Hom := gmComplex
  id := gmId
  comp _ _ := gmComp
  comp_add_left m n f f' g := by
    apply gm_ext
    intro i j h x
    rw [ev_comp _ _ h rfl]
    simp only [ev_comp _ _ h rfl, ev_add]
  comp_add_right m n f g g' := by
    apply gm_ext
    intro i j h x
    rw [ev_comp _ _ h rfl]
    simp only [ev_comp _ _ h rfl, ev_add, map_add]
  comp_smul_left m n a f g := by
    apply gm_ext
    intro i j h x
    rw [ev_comp _ _ h rfl]
    simp only [ev_comp _ _ h rfl, ev_smul]
  comp_smul_right m n a f g := by
    apply gm_ext
    intro i j h x
    rw [ev_comp _ _ h rfl]
    simp only [ev_comp _ _ h rfl, ev_smul, map_smul]
  id_comp n f := by
    apply gm_ext
    intro i j h x
    rw [ev_grade]
    rw [ev_comp _ _ _ h, ev_id]
    rfl
  comp_id n f := by
    apply gm_ext
    intro i j h x
    rw [ev_grade]
    rw [ev_comp _ _ _ (Int.add_zero i), ev_id]
    rfl
  comp_assoc m n r f g h := by
    apply gm_ext
    intro i j p x
    rw [ev_grade]
    rw [ev_comp _ _ _ (rfl : i + r = i + r), ev_comp _ _ _ (rfl : (i + r) + n = (i + r) + n)]
    rw [ev_comp _ _ p (show i + (n + r) = (i + r) + n by omega), ev_comp _ _ _ (rfl : i + r = i + r)]
  d_id X := by
    apply gm_ext
    intro i j h x
    rw [ev_diff _ h (Int.add_zero i)]
    simp only [ev_id]
    have e : i + 1 = j := by omega
    cases e
    change _ - (1 : Int) • _ = _
    simp only [one_zsmul]
    exact sub_self _
  leibniz m n f g := by
    apply gm_ext
    intro i j p x
    rw [ev_diff _ p (show i + (m + n) = (i + n) + m by omega)]
    rw [ev_comp _ _ _ (rfl : i + n = i + n), ev_comp _ _ _ (show (i + 1) + n = (i + n) + 1 by omega)]
    rw [ev_add, ev_sign, ev_grade, ev_grade]
    rw [ev_comp _ _ _ (rfl : i + n = i + n), ev_diff _ _ (rfl : (i + n) + m = (i + n) + m)]
    rw [ev_comp _ _ _ (show i + (n + 1) = (i + n) + 1 by omega), ev_diff _ _ (rfl : i + n = i + n)]
    simp only [map_sub, map_zsmul, smul_sub, ← mul_smul, eps_add]
    abel

private def gmEquiv {k : FieldData} {G : FinGroup} (X Y : GChainComplex k G) (n : Int) :
    GradedMap X Y n ≃ GHomMap X Y n where
  toFun f := ⟨fun i => ev f (i := i) rfl, fun i => (ev f (i := i) rfl).map_add,
    fun i => (ev f (i := i) rfl).map_smul, fun g i x => ev_act f (i := i) rfl g x⟩
  invFun f := ⟨fun i j ⟨h⟩ => h ▸ lin (f.toFun i) (f.map_add i) (f.map_smul i), by
    intro i j h g x
    cases h
    exact f.map_act g i x⟩
  left_inv f := by
    apply gm_ext
    intro i j h x
    cases h
    rfl
  right_inv f := by cases f; rfl

private def chainSpec (k : FieldData) (G : FinGroup) : IsChG k G (chainCat k G) where
  objEquiv := Equiv.refl _
  homEquiv := gmEquiv
  hom_add _ _ _ _ _ _ _ := rfl
  hom_d X Y n f i x := by
    change (X.complex.mod i).Carrier at x
    change ev (gmDiff f) rfl x =
      _ + -signAct (Y.complex.mod (i + (n + 1))) n
        (shift (C := fun d => (Y.complex.mod d).Carrier) (by omega : i + 1 + n = i + (n + 1))
          (ev f rfl (X.complex.d i x)))
    rw [ev_diff f (rfl : i + (n + 1) = _) rfl, differential_val, sign_eq, ev_out]
    rfl
  hom_id X i x := ev_id rfl x
  hom_comp X Y Z m n f g i x := by
    exact (ev_comp f g rfl (rfl : i + n = i + n) x).trans
      (ev_out f rfl (by omega : (i + n) + m = i + (m + n)) (ev g rfl x)).symm

end HomComplex

-- Use the same dg category for both presentations. The two equivalences
-- supply its module objects and maps, with pointwise identity and composition.
private abbrev modSpec (k : FieldData) (G : FinGroup) : IsDgMod k (bg k G) (chainCat k G) where
  objEquiv := objEquivalence k G
  homEquiv X Y n := (gmEquiv X Y n).trans (homEquivalence X Y n)
  hom_id X _ i x := (chainSpec k G).hom_id X i x
  hom_comp X Y Z m n f g _ i x := (chainSpec k G).hom_comp X Y Z m n f g i x

private abbrev idDg {k : FieldData} (C : DgCategory.{u} k) : DgFunctor C C where
  obj X := X
  map _ f := f
  map_add _ _ _ := rfl
  map_smul _ _ _ := rfl
  map_d _ _ := rfl
  map_id _ := rfl
  map_comp _ _ _ _ := rfl

private abbrev idIso {k : FieldData} (C : DgCategory.{u} k) : DgCatIso C C where
  toFun := idDg C
  invFun := idDg C
  left_inv_obj _ := rfl
  right_inv_obj _ := rfl
  left_inv_map _ _ := rfl
  right_inv_map _ _ := rfl

-- Currying turns convolution on the product into the iterated sum in
-- tensorAlgMul. Thus the tensor presentation also shares its dg category.
section Product
variable {k : FieldData} {G H : FinGroup}

private def curryProd (k : FieldData) (G H : FinGroup) :
    Piece k (prodGroup G H) 0 ≃ (G.Carrier → H.Carrier → k.Carrier) where
  toFun a g h := a.val (g,h)
  invFun a := atZero (fun p => a p.1 p.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mul_indic (k : FieldData) {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (e : p ↔ q ∧ r) :
    (if p then (1 : k.Carrier) else 0) = (if q then 1 else 0) * (if r then 1 else 0) := by
  by_cases u : q <;> by_cases v : r <;> simp [e, u, v]

private theorem prod_delta (k : FieldData) (G H : FinGroup) :
    curryProd k G H (atZero (deltaG k (prodGroup G H) (prodGroup G H).one)) =
      pureTensor k G H (deltaG k G G.one) (deltaG k H H.one) := by
  classical
  funext g h
  change deltaG k (prodGroup G H) _ (g,h) = deltaG k G G.one g * deltaG k H H.one h
  refine (delta_apply k (prodGroup G H) (prodGroup G H).one (g,h)).trans ?_
  rw [delta_apply k G, delta_apply k H]
  have e : ((g,h) : (prodGroup G H).Carrier) = (prodGroup G H).one ↔
      g = G.one ∧ h = H.one := by
    change (g,h) = (G.one,H.one) ↔ _
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  exact mul_indic k e

private theorem prodSum {M : Type} [AddCommMonoid M] (G H : FinGroup)
    (f : (prodGroup G H).Carrier → M) :
    ∑ p, f p = ∑ g : G.Carrier, ∑ h : H.Carrier, f (g,h) := by
  exact (Fintype.sum_equiv (prodSpec G H).equiv f
    (fun p => f (p.1,p.2)) (fun _ => rfl)).trans (Fintype.sum_prod_type _)

private theorem prod_conv (a b : Piece k (prodGroup G H) 0) :
    curryProd k G H (combine a b) =
      tensorAlgMul k G H (curryProd k G H a) (curryProd k G H b) := by
  funext g h
  change conv a.val b.val (g,h) = _
  unfold conv tensorAlgMul
  rw [prodSum]
  simp only [gFieldSum_eq]
  rfl

private abbrev tensorSpec (k : FieldData) (G H : FinGroup) :
    IsNaiveTensorBG k G H (bg k (prodGroup G H)) where
  objEquiv := ⟨fun _ => (PUnit.unit, PUnit.unit), fun _ => PUnit.unit,
    fun _ => rfl, fun _ => rfl⟩
  hom0Equiv := curryProd k G H
  hom_ne0 := (bgSpec k (prodGroup G H)).hom_ne0
  hom0_id := prod_delta k G H
  hom0_mul := prod_conv

end Product

section Counterexample

private abbrev ZZ := prodGroup Z2Group Z2Group
private abbrev zzSpec := prodSpec Z2Group Z2Group

private instance : DecidableEq F3Data.Carrier := inferInstanceAs (DecidableEq (Fin 3))

-- The two coordinates carry the trivial character and the parity character.
private def chi (s t : Fin 2) (i : Fin 2) : F3Data.Carrier :=
  if i = 0 ∨ (s.val + t.val) % 2 = 0 then F3Data.one else F3Data.neg F3Data.one

private theorem chi_one : ∀ i : Fin 2, chi 0 0 i = F3Data.one := by decide

private theorem chi_mul : ∀ s t u v i : Fin 2,
    chi (Z2Group.mul s u) (Z2Group.mul t v) i = F3Data.mul (chi s t i) (chi u v i) := by
  decide

private def plane : ChainComplex F3Data where
  mod _ := finVecMod F3Data 2
  d _ _ := (finVecMod F3Data 2).zero
  d_add _ _ _ := ((finVecMod F3Data 2).zero_add _).symm
  d_smul _ a _ := by
    funext i
    exact (mul_zero a).symm
  d_sq _ _ := rfl

private def diagRep : GChainComplex F3Data ZZ where
  complex := plane
  act p _ x i := F3Data.mul (chi p.1 p.2 i) (x i)
  act_add p _ x y := funext (fun i => F3Data.left_distrib _ (x i) (y i))
  act_smul p _ c x := by
    funext i
    change F3Data.mul (chi p.1 p.2 i) (F3Data.mul c (x i)) =
      F3Data.mul c (F3Data.mul (chi p.1 p.2 i) (x i))
    rw [← F3Data.mul_assoc, ← F3Data.mul_assoc, F3Data.mul_comm _ c]
  act_d p _ x := by
    funext i
    exact mul_zero (chi p.1 p.2 i)
  act_one _ x := by
    funext i
    change F3Data.mul (chi 0 0 i) (x i) = x i
    rw [chi_one, F3Data.one_mul]
  act_mul p q _ x := by
    funext i
    change F3Data.mul (chi (Z2Group.mul p.1 q.1) (Z2Group.mul p.2 q.2) i) (x i) =
      F3Data.mul (chi p.1 p.2 i) (F3Data.mul (chi q.1 q.2 i) (x i))
    exact (congrArg (fun z => F3Data.mul z (x i)) (chi_mul p.1 p.2 q.1 q.2 i)).trans
      (F3Data.mul_assoc _ _ _)

private theorem chi0 : ∀ s t : Fin 2, ∀ x : Fin 3, F3Data.mul (chi s t 0) x = x := by
  intro s t x
  fin_cases s <;> fin_cases t <;> fin_cases x <;> rfl

private theorem chi1 : ∀ s t : Fin 2, ∀ x : Fin 3,
    F3Data.mul (chi s t 1) x =
      if (s.val + t.val) % 2 = 0 then x else F3Data.neg x := by
  intro s t x
  fin_cases s <;> fin_cases t <;> fin_cases x <;> rfl

private def diagSpec : IsCounterexampleM ZZ zzSpec diagRep where
  deg0Equiv := Equiv.refl _
  deg0_add _ _ _ := rfl
  deg0_smul _ _ _ := rfl
  deg0_act0 p x := chi0 p.1 p.2 (x 0)
  deg0_act1 p x := chi1 p.1 p.2 (x 1)

private abbrev firstGen : ZZ.Carrier := ((1 : Fin 2), (0 : Fin 2))
private abbrev secondGen : ZZ.Carrier := ((0 : Fin 2), (1 : Fin 2))

private def axis (i : Fin 2) : (diagRep.complex.mod 0).Carrier :=
  fun j => if j = i then F3Data.one else F3Data.zero

private theorem axes_ne : axis 0 ≠ axis 1 := by
  intro h
  exact F3Data.zero_ne_one (congrFun h (0 : Fin 2)).symm

private theorem first_fix : diagRep.act firstGen 0 (axis 0) = axis 0 := by
  funext i
  fin_cases i <;> rfl

private theorem first_move : diagRep.act firstGen 0 (axis 1) ≠ axis 1 := by
  intro h
  have e : (2 : Fin 3) = 1 := congrFun h (1 : Fin 2)
  exact (by decide : (2 : Fin 3) ≠ 1) e

private theorem noScalar (p : ZZ.Carrier) (hp : p = firstGen ∨ p = secondGen)
    (c : F3Data.Carrier) (hc : ∀ x, diagRep.act p 0 x = (diagRep.complex.mod 0).smul c x) : False := by
  have h0 := congrFun (hc (axis 0)) (0 : Fin 2)
  have h1 := congrFun (hc (axis 1)) (1 : Fin 2)
  have hc1 : c = F3Data.one := by
    change F3Data.mul (chi p.1 p.2 0) F3Data.one = F3Data.mul c F3Data.one at h0
    exact (mul_one c).symm.trans (h0.symm.trans (chi0 p.1 p.2 F3Data.one))
  rw [hc1, KMod.one_smul] at h1
  have e : (2 : Fin 3) = 1 := by rcases hp with rfl | rfl <;> exact h1
  exact (by decide : (2 : Fin 3) ≠ 1) e

-- Counting vectors gives 3^(e*d) = 3^2. A factor of dimension one
-- makes its group generator act by a scalar on the entire tensor.
private theorem dim_cases (d e : Nat)
    (f : (Fin d → Fin e → Fin 3) ≃ (Fin 2 → Fin 3)) : d = 1 ∨ e = 1 := by
  have h := Fintype.card_congr f
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul] at h
  have he : e*d = 2 := Nat.pow_right_injective (by decide : 2 ≤ 3) h
  by_contra! hn
  have hd : d ≠ 0 := by intro hd; rw [hd, Nat.mul_zero] at he; contradiction
  have he' : e ≠ 0 := by intro hh; rw [hh, Nat.zero_mul] at he; contradiction
  have h4 := Nat.mul_le_mul (show 2 ≤ e by omega) (show 2 ≤ d by omega)
  omega

private theorem sum_row {k : FieldData} {d e : Nat} (hd : d = 1) (i : Fin d) (j : Fin e)
    (c : k.Carrier) (v : Fin d → Fin e → k.Carrier) :
    fieldFinSum k (fun i' => fieldFinSum k (fun j' =>
      k.mul (k.mul c (if j = j' then k.one else k.zero)) (v i' j'))) = k.mul c (v i j) := by
  subst d
  simp only [fieldFinSum_eq]
  change ∑ i' : Fin 1, ∑ j' : Fin e, (c * (if j = j' then 1 else 0)) * v i' j' = c * v i j
  fin_cases i
  simp [mul_ite, ite_mul]

private theorem sum_col {k : FieldData} {d e : Nat} (he : e = 1) (i : Fin d) (j : Fin e)
    (c : k.Carrier) (v : Fin d → Fin e → k.Carrier) :
    fieldFinSum k (fun i' => fieldFinSum k (fun j' =>
      k.mul (k.mul (if i = i' then k.one else k.zero) c) (v i' j'))) = k.mul c (v i j) := by
  subst e
  simp only [fieldFinSum_eq]
  change ∑ i' : Fin d, ∑ j' : Fin 1, ((if i = i' then 1 else 0) * c) * v i' j' = c * v i j
  fin_cases j
  simp [ite_mul]

private theorem tensor_scalar (X Y : FinGChainComplex F3Data Z2Group)
    (T : GChainComplex F3Data ZZ) (t : IsExtTensorDeg0 F3Data Z2Group Z2Group ZZ zzSpec X Y T)
    (dims : X.dim 0 = 1 ∨ Y.dim 0 = 1) :
    ∃ (p : ZZ.Carrier) (c : F3Data.Carrier), (p = firstGen ∨ p = secondGen) ∧
      ∀ u, T.act p 0 u = (T.complex.mod 0).smul c u := by
  rcases dims with hd | he
  · let o : Fin (X.dim 0) := ⟨0, by omega⟩
    let a : Z2Group.Carrier := (1 : Fin 2)
    let c := X.actMat a 0 o o
    have sub : Subsingleton (Fin (X.dim 0)) := by rw [hd]; infer_instance
    have const : ∀ i j, X.actMat a 0 i j = c := by
      intro i j
      rw [sub.elim i o, sub.elim j o]
    refine ⟨firstGen, c, Or.inl rfl, ?_⟩
    intro u
    apply t.deg0Equiv.injective
    funext i j
    rw [t.deg0_act, t.deg0_smul]
    change fieldFinSum F3Data (fun i' => fieldFinSum F3Data (fun j' =>
      F3Data.mul (F3Data.mul (X.actMat a 0 i i') (Y.actMat Z2Group.one 0 j j'))
        (t.deg0Equiv u i' j'))) = _
    simp only [const, Y.act_one]
    exact sum_row hd i j c (t.deg0Equiv u)
  · let o : Fin (Y.dim 0) := ⟨0, by omega⟩
    let b : Z2Group.Carrier := (1 : Fin 2)
    let c := Y.actMat b 0 o o
    have sub : Subsingleton (Fin (Y.dim 0)) := by rw [he]; infer_instance
    have const : ∀ i j, Y.actMat b 0 i j = c := by
      intro i j
      rw [sub.elim i o, sub.elim j o]
    refine ⟨secondGen, c, Or.inr rfl, ?_⟩
    intro u
    apply t.deg0Equiv.injective
    funext i j
    rw [t.deg0_act, t.deg0_smul]
    change fieldFinSum F3Data (fun i' => fieldFinSum F3Data (fun j' =>
      F3Data.mul (F3Data.mul (X.actMat Z2Group.one 0 i i') (Y.actMat b 0 j j'))
        (t.deg0Equiv u i' j'))) = _
    simp only [const, X.act_one]
    exact sum_col he i j c (t.deg0Equiv u)

-- Being scalar is preserved by any equivariant linear isomorphism.
-- Both generators on the plane have two distinct eigenvalues.
private theorem obstruction (X Y : FinGChainComplex F3Data Z2Group)
    (T : GChainComplex F3Data ZZ) (t : IsExtTensorDeg0 F3Data Z2Group Z2Group ZZ zzSpec X Y T)
    (I : GChainIso F3Data ZZ T diagRep) : False := by
  let e : (T.complex.mod 0).Carrier ≃ (diagRep.complex.mod 0).Carrier :=
    ⟨I.toFun 0, I.invFun 0, I.left_inv 0, I.right_inv 0⟩
  have hd := dim_cases (X.dim 0) (Y.dim 0) (t.deg0Equiv.symm.trans (e.trans diagSpec.deg0Equiv))
  obtain ⟨p,c,hp,hc⟩ := tensor_scalar X Y T t hd
  apply noScalar p hp c
  intro x
  obtain ⟨u, rfl⟩ := e.surjective x
  exact (I.map_act p 0 u).symm.trans
    ((congrArg (I.toFun 0) (hc u)).trans (I.map_smul 0 c u))

end Counterexample

end
end OMA.S_mo_309375

open OMA.S_mo_309375

theorem OMA.solution : type_of% @OMA.S_mo_309375.main := by
  constructor
  · intro k G H
    refine ⟨prodGroup G H, prodSpec G H,
      chainCat k G, chainCat k H, chainCat k (prodGroup G H),
      chainSpec k G, chainSpec k H, chainSpec k (prodGroup G H),
      bg k G, bg k H, bg k (prodGroup G H), bg k (prodGroup G H),
      bgSpec k G, bgSpec k H, bgSpec k (prodGroup G H), tensorSpec k G H,
      chainCat k G, chainCat k H, chainCat k (prodGroup G H),
      modSpec k G, modSpec k H, modSpec k (prodGroup G H),
      idIso _, idIso _, idIso _, idIso _, ?_, ?_, ?_, ?_⟩
    · intro a b p
      rfl
    · intro X
      refine ⟨fun _ => Equiv.refl _, ?_⟩
      intro i a x
      rw [gSum_eq]
      exact ord_extend X a i x
    · intro Y
      refine ⟨fun _ => Equiv.refl _, ?_⟩
      intro i b x
      rw [gSum_eq]
      exact ord_extend Y b i x
    · intro Z
      refine ⟨fun _ => Equiv.refl _, ?_⟩
      intro i a b z
      simp only [gSum_eq]
      refine (ord_extend Z (fun p => k.mul (a p.1) (b p.2)) i z).trans ?_
      exact prodSum G H (fun p =>
        (Z.complex.mod i).smul (k.mul (a p.1) (b p.2)) (Z.act p i z))

  · refine ⟨ZZ, zzSpec, diagRep, diagSpec, ?_, obstruction⟩
    exact ⟨axes_ne, first_fix, first_move⟩
