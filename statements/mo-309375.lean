import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_309375

/-!
# Formalization of MathOverflow 309375: A tensor product for dg-categories

Source: https://mathoverflow.net/questions/309375

For finite groups `G`, `H` and a field `k`, let `Ch^G` denote the dg-category of
`G`-representations in chain complexes over `k`. We formalize:
1. The affirmative answer via the completed (Morita / Toen) tensor product of
   presentable dg-categories: `Ch^G ≅ DgMod(B_k G)`, `B_k G ⊗_naive B_k H ≅ B_k(G × H)`,
   and canonically `Ch^{G × H} ≅ DgMod(B_k G ⊗_naive B_k H) = Ch^G ⊗̂ Ch^H` for every
   field `k` and every pair of finite groups `G, H`.
2. The exact obstruction showing why the naive tensor product does not suffice:
   for `k = F_3` and `G = H = Z/2Z`, the 2-dimensional representation
   `M = χ_{0,0} ⊕ χ_{1,1}` in `Ch^{G × H}` is not isomorphic to any external tensor
   product `X ⊠ Y` of finite-dimensional `G`- and `H`-chain complexes.
3. The direct contrast showing that the same `M` lies in the completed tensor product
   `DgMod(B_{F_3} Z_2 ⊗_naive B_{F_3} Z_2)` via the canonical isomorphism `Θ`.
-/

/-- Transport across an equality of indices in a type family. -/
def shift {ι : Type _} {C : ι → Type _} {a b : ι} (h : a = b) (x : C a) : C b :=
  h ▸ x

/-- A field axiomatized constructively without external algebra imports. -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  zero_ne_one : zero ≠ one
  inv_mul_cancel : ∀ x, x ≠ zero → mul (inv x) x = one

/-- A finite group equipped with an explicit finite enumeration `equivFin`. -/
structure FinGroup where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  inv_mul_cancel : ∀ x, mul (inv x) x = one
  mul_inv_cancel : ∀ x, mul x (inv x) = one
  order : Nat
  equivFin : Carrier ≃ Fin order

/-- Specification that `GH` is the direct product finite group `G × H`. -/
structure IsProdFinGroup (G H GH : FinGroup) where
  equiv : GH.Carrier ≃ (G.Carrier × H.Carrier)
  map_one : equiv GH.one = (G.one, H.one)
  map_mul : ∀ x y, equiv (GH.mul x y) = (G.mul (equiv x).1 (equiv y).1, H.mul (equiv x).2 (equiv y).2)
  map_inv : ∀ x, equiv (GH.inv x) = (G.inv (equiv x).1, H.inv (equiv x).2)

/-- A `k`-vector space / module. -/
structure KMod (k : FieldData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (k.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (k.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul k.one x = x

/-- Finite sum in a `k`-module indexed by `Fin n`. -/
def modFinSum {k : FieldData} (M : KMod k) : ∀ {n : Nat}, (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | _ + 1, f => M.add (modFinSum M (fun i => f i.castSucc)) (f (Fin.last _))

/-- Sum over a finite group `G` in a `k`-module `M`. -/
def gSum {k : FieldData} (G : FinGroup) (M : KMod k) (f : G.Carrier → M.Carrier) : M.Carrier :=
  modFinSum M (fun i => f (G.equivFin.symm i))

/-- Finite sum in a field `k` indexed by `Fin n`. -/
def fieldFinSum (k : FieldData) : ∀ {n : Nat}, (Fin n → k.Carrier) → k.Carrier
  | 0, _ => k.zero
  | _ + 1, f => k.add (fieldFinSum k (fun i => f i.castSucc)) (f (Fin.last _))

/-- Sum over a finite group `G` in a field `k`. -/
def gFieldSum (k : FieldData) (G : FinGroup) (f : G.Carrier → k.Carrier) : k.Carrier :=
  fieldFinSum k (fun i => f (G.equivFin.symm i))

/-- Cochain complex over a field `k` with differential of degree `+1`. -/
structure ChainComplex (k : FieldData) where
  mod : Int → KMod k
  d : ∀ n, (mod n).Carrier → (mod (n + 1)).Carrier
  d_add : ∀ n x y, d n ((mod n).add x y) = (mod (n + 1)).add (d n x) (d n y)
  d_smul : ∀ n a x, d n ((mod n).smul a x) = (mod (n + 1)).smul a (d n x)
  d_sq : ∀ n x, d (n + 1) (d n x) = (mod (n + 1 + 1)).zero

/-- Sign `(-1)^m` acting on an element of a `k`-module. -/
def signAct {k : FieldData} (M : KMod k) (m : Int) (x : M.Carrier) : M.Carrier :=
  if m % 2 = 0 then x else M.neg x

/-- A dg-category over a field `k` (universe-polymorphic in objects). -/
structure DgCategory.{u} (k : FieldData) where
  Obj : Type u
  Hom : Obj → Obj → ChainComplex k
  id : ∀ X, ((Hom X X).mod 0).Carrier
  comp : ∀ {X Y Z : Obj} (m n : Int),
    ((Hom Y Z).mod m).Carrier → ((Hom X Y).mod n).Carrier → ((Hom X Z).mod (m + n)).Carrier
  comp_add_left : ∀ {X Y Z : Obj} (m n : Int)
    (f₁ f₂ : ((Hom Y Z).mod m).Carrier) (g : ((Hom X Y).mod n).Carrier),
    comp m n (((Hom Y Z).mod m).add f₁ f₂) g =
      ((Hom X Z).mod (m + n)).add (comp m n f₁ g) (comp m n f₂ g)
  comp_add_right : ∀ {X Y Z : Obj} (m n : Int)
    (f : ((Hom Y Z).mod m).Carrier) (g₁ g₂ : ((Hom X Y).mod n).Carrier),
    comp m n f (((Hom X Y).mod n).add g₁ g₂) =
      ((Hom X Z).mod (m + n)).add (comp m n f g₁) (comp m n f g₂)
  comp_smul_left : ∀ {X Y Z : Obj} (m n : Int) (a : k.Carrier)
    (f : ((Hom Y Z).mod m).Carrier) (g : ((Hom X Y).mod n).Carrier),
    comp m n (((Hom Y Z).mod m).smul a f) g =
      ((Hom X Z).mod (m + n)).smul a (comp m n f g)
  comp_smul_right : ∀ {X Y Z : Obj} (m n : Int) (a : k.Carrier)
    (f : ((Hom Y Z).mod m).Carrier) (g : ((Hom X Y).mod n).Carrier),
    comp m n f (((Hom X Y).mod n).smul a g) =
      ((Hom X Z).mod (m + n)).smul a (comp m n f g)
  id_comp : ∀ {X Y : Obj} (n : Int) (f : ((Hom X Y).mod n).Carrier),
    shift (C := fun d => ((Hom X Y).mod d).Carrier) (Int.zero_add n)
      (comp 0 n (id Y) f) = f
  comp_id : ∀ {X Y : Obj} (n : Int) (f : ((Hom X Y).mod n).Carrier),
    shift (C := fun d => ((Hom X Y).mod d).Carrier) (Int.add_zero n)
      (comp n 0 f (id X)) = f
  comp_assoc : ∀ {W X Y Z : Obj} (m n r : Int)
    (f : ((Hom Y Z).mod m).Carrier) (g : ((Hom X Y).mod n).Carrier) (h : ((Hom W X).mod r).Carrier),
    shift (C := fun d => ((Hom W Z).mod d).Carrier) (Int.add_assoc m n r)
      (comp (m + n) r (comp m n f g) h) =
      comp m (n + r) f (comp n r g h)
  d_id : ∀ X, (Hom X X).d 0 (id X) = ((Hom X X).mod (0 + 1)).zero
  leibniz : ∀ {X Y Z : Obj} (m n : Int)
    (f : ((Hom Y Z).mod m).Carrier) (g : ((Hom X Y).mod n).Carrier),
    (Hom X Z).d (m + n) (comp m n f g) =
      ((Hom X Z).mod (m + n + 1)).add
        (shift (C := fun d => ((Hom X Z).mod d).Carrier)
          (Int.add_right_comm m 1 n)
          (comp (m + 1) n ((Hom Y Z).d m f) g))
        (signAct ((Hom X Z).mod (m + n + 1)) m
          (shift (C := fun d => ((Hom X Z).mod d).Carrier)
            (Int.add_assoc m n 1).symm
            (comp m (n + 1) f ((Hom X Y).d n g))))

/-- A dg-functor between dg-categories over `k`. -/
structure DgFunctor.{u, v} {k : FieldData} (C : DgCategory.{u} k) (D : DgCategory.{v} k) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y} n, ((C.Hom X Y).mod n).Carrier → ((D.Hom (obj X) (obj Y)).mod n).Carrier
  map_add : ∀ {X Y} n f g,
    map (X := X) (Y := Y) n (((C.Hom X Y).mod n).add f g) =
      ((D.Hom (obj X) (obj Y)).mod n).add (map n f) (map n g)
  map_smul : ∀ {X Y} n a f,
    map (X := X) (Y := Y) n (((C.Hom X Y).mod n).smul a f) =
      ((D.Hom (obj X) (obj Y)).mod n).smul a (map n f)
  map_d : ∀ {X Y} n f,
    map (X := X) (Y := Y) (n + 1) ((C.Hom X Y).d n f) =
      (D.Hom (obj X) (obj Y)).d n (map n f)
  map_id : ∀ X, map 0 (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (m n : Int)
    (f : ((C.Hom Y Z).mod m).Carrier) (g : ((C.Hom X Y).mod n).Carrier),
    map (m + n) (C.comp m n f g) =
      D.comp m n (map m f) (map n g)

/-- Strict isomorphism of dg-categories over `k`. -/
structure DgCatIso.{u, v} {k : FieldData} (C : DgCategory.{u} k) (D : DgCategory.{v} k) where
  toFun : DgFunctor C D
  invFun : DgFunctor D C
  left_inv_obj : ∀ X, invFun.obj (toFun.obj X) = X
  right_inv_obj : ∀ Y, toFun.obj (invFun.obj Y) = Y
  left_inv_map : ∀ {X Y} n (f : ((C.Hom X Y).mod n).Carrier),
    invFun.map n (toFun.map n f) =
      cast (by rw [left_inv_obj X, left_inv_obj Y]) f
  right_inv_map : ∀ {X Y} n (f : ((D.Hom X Y).mod n).Carrier),
    toFun.map n (invFun.map n f) =
      cast (by rw [right_inv_obj X, right_inv_obj Y]) f

/-- A `G`-representation in cochain complexes over `k`. -/
structure GChainComplex (k : FieldData) (G : FinGroup) where
  complex : ChainComplex k
  act : G.Carrier → ∀ n, (complex.mod n).Carrier → (complex.mod n).Carrier
  act_add : ∀ g n x y, act g n ((complex.mod n).add x y) = (complex.mod n).add (act g n x) (act g n y)
  act_smul : ∀ g n a x, act g n ((complex.mod n).smul a x) = (complex.mod n).smul a (act g n x)
  act_d : ∀ g n x, act g (n + 1) (complex.d n x) = complex.d n (act g n x)
  act_one : ∀ n x, act G.one n x = x
  act_mul : ∀ g h n x, act (G.mul g h) n x = act g n (act h n x)

/-- A degree-`n` `G`-equivariant graded `k`-linear map between `G`-chain complexes. -/
structure GHomMap {k : FieldData} {G : FinGroup}
    (X Y : GChainComplex k G) (n : Int) where
  toFun : ∀ i, (X.complex.mod i).Carrier → (Y.complex.mod (i + n)).Carrier
  map_add : ∀ i x y,
    toFun i ((X.complex.mod i).add x y) = (Y.complex.mod (i + n)).add (toFun i x) (toFun i y)
  map_smul : ∀ i a x,
    toFun i ((X.complex.mod i).smul a x) = (Y.complex.mod (i + n)).smul a (toFun i x)
  map_act : ∀ g i x,
    toFun i (X.act g i x) = Y.act g (i + n) (toFun i x)

/-- A `G`-equivariant isomorphism of `G`-chain complexes (degree 0, commuting with `d`). -/
structure GChainIso (k : FieldData) (G : FinGroup) (X Y : GChainComplex k G) where
  toFun : ∀ i, (X.complex.mod i).Carrier → (Y.complex.mod i).Carrier
  invFun : ∀ i, (Y.complex.mod i).Carrier → (X.complex.mod i).Carrier
  left_inv : ∀ i x, invFun i (toFun i x) = x
  right_inv : ∀ i y, toFun i (invFun i y) = y
  map_add : ∀ i x y,
    toFun i ((X.complex.mod i).add x y) = (Y.complex.mod i).add (toFun i x) (toFun i y)
  map_smul : ∀ i a x,
    toFun i ((X.complex.mod i).smul a x) = (Y.complex.mod i).smul a (toFun i x)
  map_d : ∀ i x, toFun (i + 1) (X.complex.d i x) = Y.complex.d i (toFun i x)
  map_act : ∀ g i x, toFun i (X.act g i x) = Y.act g i (toFun i x)

/-- Specification that `C` is the dg-category `Ch^G` of `G`-chain complexes over `k`. -/
structure IsChG (k : FieldData) (G : FinGroup) (C : DgCategory.{1} k) where
  objEquiv : C.Obj ≃ GChainComplex k G
  homEquiv : ∀ X Y n,
    ((C.Hom X Y).mod n).Carrier ≃ GHomMap (objEquiv X) (objEquiv Y) n
  hom_add : ∀ X Y n f g i x,
    (homEquiv X Y n (((C.Hom X Y).mod n).add f g)).toFun i x =
      ((objEquiv Y).complex.mod (i + n)).add
        ((homEquiv X Y n f).toFun i x) ((homEquiv X Y n g).toFun i x)
  hom_d : ∀ X Y n f i x,
    (homEquiv X Y (n + 1) ((C.Hom X Y).d n f)).toFun i x =
      ((objEquiv Y).complex.mod (i + (n + 1))).add
        (shift (C := fun d => ((objEquiv Y).complex.mod d).Carrier)
          (by omega : (i + n) + 1 = i + (n + 1))
          ((objEquiv Y).complex.d (i + n) ((homEquiv X Y n f).toFun i x)))
        (((objEquiv Y).complex.mod (i + (n + 1))).neg
          (signAct ((objEquiv Y).complex.mod (i + (n + 1))) n
            (shift (C := fun d => ((objEquiv Y).complex.mod d).Carrier)
              (by omega : (i + 1) + n = i + (n + 1))
              ((homEquiv X Y n f).toFun (i + 1) ((objEquiv X).complex.d i x)))))
  hom_id : ∀ X i x,
    (homEquiv X X 0 (C.id X)).toFun i x =
      shift (C := fun d => ((objEquiv X).complex.mod d).Carrier) (by omega : i = i + 0) x
  hom_comp : ∀ X Y Z m n f g i x,
    (homEquiv X Z (m + n) (C.comp m n f g)).toFun i x =
      shift (C := fun d => ((objEquiv Z).complex.mod d).Carrier)
        (by omega : (i + n) + m = i + (m + n))
        ((homEquiv Y Z m f).toFun (i + n) ((homEquiv X Y n g).toFun i x))

/-- Pointwise addition on `G.Carrier → k.Carrier`. -/
def gAlgAdd (k : FieldData) (G : FinGroup) (a b : G.Carrier → k.Carrier) :
    G.Carrier → k.Carrier :=
  fun g => k.add (a g) (b g)

/-- Convolution multiplication on the group algebra `k[G]`. -/
def gAlgMul (k : FieldData) (G : FinGroup) (a b : G.Carrier → k.Carrier) :
    G.Carrier → k.Carrier :=
  fun g => gFieldSum k G (fun x => k.mul (a x) (b (G.mul (G.inv x) g)))

/-- Dirac delta basis element `δ_g` in `k[G]`. -/
def deltaG (k : FieldData) (G : FinGroup) (g : G.Carrier) : G.Carrier → k.Carrier :=
  fun g' => if G.equivFin g' = G.equivFin g then k.one else k.zero

/-- Specification that `B` is the one-object dg-category `B_k G` with `End(*) = k[G]`. -/
structure IsBG (k : FieldData) (G : FinGroup) (B : DgCategory.{0} k) where
  objEquiv : B.Obj ≃ PUnit
  hom0Equiv : ((B.Hom (objEquiv.symm PUnit.unit) (objEquiv.symm PUnit.unit)).mod 0).Carrier ≃
    (G.Carrier → k.Carrier)
  hom_ne0 : ∀ n, n ≠ 0 →
    ((B.Hom (objEquiv.symm PUnit.unit) (objEquiv.symm PUnit.unit)).mod n).Carrier ≃ PUnit
  hom0_add : ∀ a b,
    hom0Equiv (((B.Hom _ _).mod 0).add a b) = gAlgAdd k G (hom0Equiv a) (hom0Equiv b)
  hom0_id : hom0Equiv (B.id (objEquiv.symm PUnit.unit)) = deltaG k G G.one
  hom0_mul : ∀ a b,
    hom0Equiv (shift (C := fun d => ((B.Hom _ _).mod d).Carrier) (rfl : (0 : Int) + 0 = 0)
      (B.comp 0 0 a b)) = gAlgMul k G (hom0Equiv a) (hom0Equiv b)

/-- Pure tensor `a ⊗ b` in `k[G] ⊗_k k[H]` realized on `G × H → k`. -/
def pureTensor (k : FieldData) (G H : FinGroup)
    (a : G.Carrier → k.Carrier) (b : H.Carrier → k.Carrier) :
    G.Carrier → H.Carrier → k.Carrier :=
  fun g h => k.mul (a g) (b h)

/-- Convolution multiplication on the tensor product algebra `k[G] ⊗_k k[H]`. -/
def tensorAlgMul (k : FieldData) (G H : FinGroup)
    (F₁ F₂ : G.Carrier → H.Carrier → k.Carrier) :
    G.Carrier → H.Carrier → k.Carrier :=
  fun g h =>
    gFieldSum k G (fun x =>
      gFieldSum k H (fun y =>
        k.mul (F₁ x y) (F₂ (G.mul (G.inv x) g) (H.mul (H.inv y) h))))

/-- Specification that `T` is the naive tensor product `B_k G ⊗_naive B_k H`. -/
structure IsNaiveTensorBG (k : FieldData) (G H : FinGroup) (T : DgCategory.{0} k) where
  objEquiv : T.Obj ≃ (PUnit × PUnit)
  hom0Equiv :
    ((T.Hom (objEquiv.symm (PUnit.unit, PUnit.unit))
      (objEquiv.symm (PUnit.unit, PUnit.unit))).mod 0).Carrier ≃
    (G.Carrier → H.Carrier → k.Carrier)
  hom_ne0 : ∀ n, n ≠ 0 →
    ((T.Hom (objEquiv.symm (PUnit.unit, PUnit.unit))
      (objEquiv.symm (PUnit.unit, PUnit.unit))).mod n).Carrier ≃ PUnit
  hom0_id :
    hom0Equiv (T.id (objEquiv.symm (PUnit.unit, PUnit.unit))) =
      pureTensor k G H (deltaG k G G.one) (deltaG k H H.one)
  hom0_mul : ∀ F₁ F₂,
    hom0Equiv (shift (C := fun d => ((T.Hom _ _).mod d).Carrier) (rfl : (0 : Int) + 0 = 0)
      (T.comp 0 0 F₁ F₂)) = tensorAlgMul k G H (hom0Equiv F₁) (hom0Equiv F₂)

/-- A left dg-module over a small dg-category `B` (a dg-functor `B → Ch_k`). -/
structure DgModObj (k : FieldData) (B : DgCategory.{0} k) where
  fiber : B.Obj → ChainComplex k
  act : ∀ {b₁ b₂ : B.Obj} (m n : Int),
    ((B.Hom b₁ b₂).mod m).Carrier → ((fiber b₁).mod n).Carrier → ((fiber b₂).mod (m + n)).Carrier
  act_add_left : ∀ {b₁ b₂ : B.Obj} (m n : Int)
    (f₁ f₂ : ((B.Hom b₁ b₂).mod m).Carrier) (x : ((fiber b₁).mod n).Carrier),
    act m n (((B.Hom b₁ b₂).mod m).add f₁ f₂) x =
      ((fiber b₂).mod (m + n)).add (act m n f₁ x) (act m n f₂ x)
  act_add_right : ∀ {b₁ b₂ : B.Obj} (m n : Int)
    (f : ((B.Hom b₁ b₂).mod m).Carrier) (x₁ x₂ : ((fiber b₁).mod n).Carrier),
    act m n f (((fiber b₁).mod n).add x₁ x₂) =
      ((fiber b₂).mod (m + n)).add (act m n f x₁) (act m n f x₂)
  act_smul_left : ∀ {b₁ b₂ : B.Obj} (m n : Int) (a : k.Carrier)
    (f : ((B.Hom b₁ b₂).mod m).Carrier) (x : ((fiber b₁).mod n).Carrier),
    act m n (((B.Hom b₁ b₂).mod m).smul a f) x =
      ((fiber b₂).mod (m + n)).smul a (act m n f x)
  act_smul_right : ∀ {b₁ b₂ : B.Obj} (m n : Int) (a : k.Carrier)
    (f : ((B.Hom b₁ b₂).mod m).Carrier) (x : ((fiber b₁).mod n).Carrier),
    act m n f (((fiber b₁).mod n).smul a x) =
      ((fiber b₂).mod (m + n)).smul a (act m n f x)
  act_id : ∀ {b : B.Obj} (n : Int) (x : ((fiber b).mod n).Carrier),
    shift (C := fun d => ((fiber b).mod d).Carrier) (Int.zero_add n)
      (act 0 n (B.id b) x) = x
  act_comp : ∀ {b₁ b₂ b₃ : B.Obj} (m n r : Int)
    (f : ((B.Hom b₂ b₃).mod m).Carrier) (g : ((B.Hom b₁ b₂).mod n).Carrier)
    (x : ((fiber b₁).mod r).Carrier),
    shift (C := fun d => ((fiber b₃).mod d).Carrier) (Int.add_assoc m n r)
      (act (m + n) r (B.comp m n f g) x) =
      act m (n + r) f (act n r g x)
  act_leibniz : ∀ {b₁ b₂ : B.Obj} (m n : Int)
    (f : ((B.Hom b₁ b₂).mod m).Carrier) (x : ((fiber b₁).mod n).Carrier),
    (fiber b₂).d (m + n) (act m n f x) =
      ((fiber b₂).mod (m + n + 1)).add
        (shift (C := fun d => ((fiber b₂).mod d).Carrier)
          (Int.add_right_comm m 1 n)
          (act (m + 1) n ((B.Hom b₁ b₂).d m f) x))
        (signAct ((fiber b₂).mod (m + n + 1)) m
          (shift (C := fun d => ((fiber b₂).mod d).Carrier)
            (Int.add_assoc m n 1).symm
            (act m (n + 1) f ((fiber b₁).d n x))))

/-- A degree-`n` morphism of dg-modules over `B` (with Koszul sign `(-1)^{n * m}`). -/
structure DgModHom {k : FieldData} {B : DgCategory.{0} k}
    (F G : DgModObj k B) (n : Int) where
  toFun : ∀ b i, ((F.fiber b).mod i).Carrier → ((G.fiber b).mod (i + n)).Carrier
  map_add : ∀ b i x y,
    toFun b i (((F.fiber b).mod i).add x y) =
      ((G.fiber b).mod (i + n)).add (toFun b i x) (toFun b i y)
  map_smul : ∀ b i a x,
    toFun b i (((F.fiber b).mod i).smul a x) =
      ((G.fiber b).mod (i + n)).smul a (toFun b i x)
  map_act : ∀ {b₁ b₂} m i f x,
    toFun b₂ (m + i) (F.act m i f x) =
      signAct ((G.fiber b₂).mod ((m + i) + n)) (n * m)
        (shift (C := fun d => ((G.fiber b₂).mod d).Carrier)
          (by omega : m + (i + n) = (m + i) + n)
          (G.act m (i + n) f (toFun b₁ i x)))

/-- Specification that `M` is the dg-category `DgMod(B)` of left dg-modules over `B`. -/
structure IsDgMod (k : FieldData) (B : DgCategory.{0} k) (M : DgCategory.{1} k) where
  objEquiv : M.Obj ≃ DgModObj k B
  homEquiv : ∀ F G n,
    ((M.Hom F G).mod n).Carrier ≃ DgModHom (objEquiv F) (objEquiv G) n
  hom_id : ∀ F b i x,
    (homEquiv F F 0 (M.id F)).toFun b i x =
      shift (C := fun d => (((objEquiv F).fiber b).mod d).Carrier) (by omega : i = i + 0) x
  hom_comp : ∀ F G H m n η ξ b i x,
    (homEquiv F H (m + n) (M.comp m n η ξ)).toFun b i x =
      shift (C := fun d => (((objEquiv H).fiber b).mod d).Carrier)
        (by omega : (i + n) + m = i + (m + n))
        ((homEquiv G H m η).toFun b (i + n) ((homEquiv F G n ξ).toFun b i x))

/-- Finite-dimensional `G`-representation in chain complexes over `k`: degree `i` is `Fin (dim i) → k`. -/
structure FinGChainComplex (k : FieldData) (G : FinGroup) where
  dim : Int → Nat
  dMat : ∀ i, Fin (dim (i + 1)) → Fin (dim i) → k.Carrier
  actMat : G.Carrier → ∀ i, Fin (dim i) → Fin (dim i) → k.Carrier
  d_sq : ∀ i r c,
    fieldFinSum k (fun j => k.mul (dMat (i + 1) r j) (dMat i j c)) = k.zero
  act_one : ∀ i r c,
    actMat G.one i r c = if r = c then k.one else k.zero
  act_mul : ∀ g h i r c,
    actMat (G.mul g h) i r c =
      fieldFinSum k (fun j => k.mul (actMat g i r j) (actMat h i j c))
  act_d : ∀ g i r c,
    fieldFinSum k (fun j => k.mul (actMat g (i + 1) r j) (dMat i j c)) =
      fieldFinSum k (fun j => k.mul (dMat i r j) (actMat g i j c))

/-- Underlying `k`-module `Fin d → k` of a finite-dimensional coordinate space. -/
def finVecMod (k : FieldData) (d : Nat) : KMod k where
  Carrier := Fin d → k.Carrier
  zero := fun _ => k.zero
  add := fun u v i => k.add (u i) (v i)
  neg := fun u i => k.neg (u i)
  smul := fun a u i => k.mul a (u i)
  add_assoc := fun u v w => funext (fun i => k.add_assoc (u i) (v i) (w i))
  add_comm := fun u v => funext (fun i => k.add_comm (u i) (v i))
  zero_add := fun u => funext (fun i => k.zero_add (u i))
  add_left_neg := fun u => funext (fun i => k.add_left_neg (u i))
  smul_add := fun a u v => funext (fun i => k.left_distrib a (u i) (v i))
  add_smul := fun a b u => funext (fun i => by
    rw [k.mul_comm, k.left_distrib, k.mul_comm (u i) a, k.mul_comm (u i) b])
  mul_smul := fun a b u => funext (fun i => k.mul_assoc a b (u i))
  one_smul := fun u => funext (fun i => k.one_mul (u i))

/-- Specification that `X_G` is the `G`-chain complex induced by a `FinGChainComplex`. -/
structure IsFinGChainModel (k : FieldData) (G : FinGroup)
    (F : FinGChainComplex k G) (X : GChainComplex k G) where
  compEquiv : ∀ i, (X.complex.mod i).Carrier ≃ (Fin (F.dim i) → k.Carrier)
  map_add : ∀ i u v r,
    compEquiv i ((X.complex.mod i).add u v) r =
      k.add (compEquiv i u r) (compEquiv i v r)
  map_smul : ∀ i a u r,
    compEquiv i ((X.complex.mod i).smul a u) r =
      k.mul a (compEquiv i u r)
  map_d : ∀ i u r,
    compEquiv (i + 1) (X.complex.d i u) r =
      fieldFinSum k (fun j => k.mul (F.dMat i r j) (compEquiv i u j))
  map_act : ∀ g i u r,
    compEquiv i (X.act g i u) r =
      fieldFinSum k (fun j => k.mul (F.actMat g i r j) (compEquiv i u j))

/-- Specification that `XY` is the external tensor product `X ⊠ Y` in degree 0 for `G × H`. -/
structure IsExtTensorDeg0 (k : FieldData) (G H GH : FinGroup) (hGH : IsProdFinGroup G H GH)
    (X : FinGChainComplex k G) (Y : FinGChainComplex k H) (XY : GChainComplex k GH) where
  deg0Equiv : (XY.complex.mod 0).Carrier ≃ (Fin (X.dim 0) → Fin (Y.dim 0) → k.Carrier)
  deg0_add : ∀ u v i j,
    deg0Equiv ((XY.complex.mod 0).add u v) i j =
      k.add (deg0Equiv u i j) (deg0Equiv v i j)
  deg0_smul : ∀ a u i j,
    deg0Equiv ((XY.complex.mod 0).smul a u) i j =
      k.mul a (deg0Equiv u i j)
  deg0_act : ∀ gh u i j,
    deg0Equiv (XY.act gh 0 u) i j =
      fieldFinSum k (fun i' =>
        fieldFinSum k (fun j' =>
          k.mul (k.mul (X.actMat (hGH.equiv gh).1 0 i i') (Y.actMat (hGH.equiv gh).2 0 j j'))
            (deg0Equiv u i' j')))

/-- The concrete finite field `F_3` (`Fin 3`). -/
def F3Data : FieldData where
  Carrier := Fin 3
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv := fun a => a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  inv_mul_cancel := by decide

/-- The concrete cyclic group `Z/2Z` (`Fin 2`). -/
def Z2Group : FinGroup where
  Carrier := Fin 2
  mul := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  one := ⟨0, by decide⟩
  inv := fun a => a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_inv_cancel := by decide
  order := 2
  equivFin := Equiv.refl (Fin 2)

/-- Specification of the 2-dimensional `Z/2 × Z/2`-representation `M = χ_{0,0} ⊕ χ_{1,1}` over `F_3`
    concentrated in degree `0`. -/
structure IsCounterexampleM (GH : FinGroup) (hGH : IsProdFinGroup Z2Group Z2Group GH)
    (M : GChainComplex F3Data GH) where
  deg0Equiv : (M.complex.mod 0).Carrier ≃ (Fin 2 → Fin 3)
  deg0_add : ∀ u v i,
    deg0Equiv ((M.complex.mod 0).add u v) i = F3Data.add (deg0Equiv u i) (deg0Equiv v i)
  deg0_smul : ∀ a u i,
    deg0Equiv ((M.complex.mod 0).smul a u) i = F3Data.mul a (deg0Equiv u i)
  deg0_act0 : ∀ gh u,
    deg0Equiv (M.act gh 0 u) ⟨0, by decide⟩ = deg0Equiv u ⟨0, by decide⟩
  deg0_act1 : ∀ gh u,
    deg0Equiv (M.act gh 0 u) ⟨1, by decide⟩ =
      if ((hGH.equiv gh).1.val + (hGH.equiv gh).2.val) % 2 = 0
      then deg0Equiv u ⟨1, by decide⟩
      else F3Data.neg (deg0Equiv u ⟨1, by decide⟩)

theorem main :
    -- Part 1: Affirmative answer for ALL fields `k` and ALL finite groups `G, H` via the
    -- completed (Morita / Toen) tensor product `Ch^G ⊗̂ Ch^H := DgMod(B_k G ⊗_naive B_k H)`.
    (∀ (k : FieldData) (G H : FinGroup),
      ∃ (GH : FinGroup) (hGH : IsProdFinGroup G H GH)
        (C_G C_H C_GH : DgCategory.{1} k)
        (hC_G : IsChG k G C_G) (hC_H : IsChG k H C_H) (hC_GH : IsChG k GH C_GH)
        (B_G B_H B_GH T_GH : DgCategory.{0} k)
        (hB_G : IsBG k G B_G) (hB_H : IsBG k H B_H)
        (hB_GH : IsBG k GH B_GH) (hT_GH : IsNaiveTensorBG k G H T_GH)
        (M_G M_H M_T : DgCategory.{1} k)
        (hM_G : IsDgMod k B_G M_G) (hM_H : IsDgMod k B_H M_H) (hM_T : IsDgMod k T_GH M_T)
        (Φ_G : DgCatIso C_G M_G)
        (Φ_H : DgCatIso C_H M_H)
        (Ψ : DgCatIso T_GH B_GH)
        (Θ : DgCatIso C_GH M_T),
        -- (1a) `Ψ : B_k G ⊗_naive B_k H ≅ B_k(G × H)` is the canonical pure-tensor isomorphism.
        (∀ (a : G.Carrier → k.Carrier) (b : H.Carrier → k.Carrier) (gh : GH.Carrier),
          hB_GH.hom0Equiv
            (cast (by
              have h1 : Ψ.toFun.obj (hT_GH.objEquiv.symm (PUnit.unit, PUnit.unit)) =
                  hB_GH.objEquiv.symm PUnit.unit := by
                apply hB_GH.objEquiv.injective; cases hB_GH.objEquiv _; rfl
              rw [h1])
              (Ψ.toFun.map 0 (hT_GH.hom0Equiv.symm (pureTensor k G H a b)))) gh =
            k.mul (a (hGH.equiv gh).1) (b (hGH.equiv gh).2)) ∧
        -- (1b) `Φ_G : Ch^G ≅ DgMod(B_k G)` acts on objects by the canonical group-algebra action.
        (∀ (X : C_G.Obj),
          ∃ (eX : ∀ n, ((hC_G.objEquiv X).complex.mod n).Carrier ≃
              (((hM_G.objEquiv (Φ_G.toFun.obj X)).fiber (hB_G.objEquiv.symm PUnit.unit)).mod n).Carrier),
            ∀ (n : Int) (a : G.Carrier → k.Carrier)
              (x : ((hC_G.objEquiv X).complex.mod n).Carrier),
              shift (C := fun d => (((hM_G.objEquiv (Φ_G.toFun.obj X)).fiber
                (hB_G.objEquiv.symm PUnit.unit)).mod d).Carrier) (Int.zero_add n)
                ((hM_G.objEquiv (Φ_G.toFun.obj X)).act 0 n (hB_G.hom0Equiv.symm a) (eX n x)) =
                eX n (gSum G ((hC_G.objEquiv X).complex.mod n)
                  (fun g => ((hC_G.objEquiv X).complex.mod n).smul (a g)
                    ((hC_G.objEquiv X).act g n x)))) ∧
        -- (1c) `Φ_H : Ch^H ≅ DgMod(B_k H)` acts on objects by the canonical group-algebra action.
        (∀ (Y : C_H.Obj),
          ∃ (eY : ∀ n, ((hC_H.objEquiv Y).complex.mod n).Carrier ≃
              (((hM_H.objEquiv (Φ_H.toFun.obj Y)).fiber (hB_H.objEquiv.symm PUnit.unit)).mod n).Carrier),
            ∀ (n : Int) (b : H.Carrier → k.Carrier)
              (y : ((hC_H.objEquiv Y).complex.mod n).Carrier),
              shift (C := fun d => (((hM_H.objEquiv (Φ_H.toFun.obj Y)).fiber
                (hB_H.objEquiv.symm PUnit.unit)).mod d).Carrier) (Int.zero_add n)
                ((hM_H.objEquiv (Φ_H.toFun.obj Y)).act 0 n (hB_H.hom0Equiv.symm b) (eY n y)) =
                eY n (gSum H ((hC_H.objEquiv Y).complex.mod n)
                  (fun h => ((hC_H.objEquiv Y).complex.mod n).smul (b h)
                    ((hC_H.objEquiv Y).act h n y)))) ∧
        -- (1d) `Θ : Ch^{G × H} ≅ DgMod(B_k G ⊗_naive B_k H)` acts on pure tensors `a ⊗ b`
        -- by the canonical double group-algebra sum.
        (∀ (Z : C_GH.Obj),
          ∃ (eZ : ∀ n, ((hC_GH.objEquiv Z).complex.mod n).Carrier ≃
              (((hM_T.objEquiv (Θ.toFun.obj Z)).fiber
                (hT_GH.objEquiv.symm (PUnit.unit, PUnit.unit))).mod n).Carrier),
            ∀ (n : Int) (a : G.Carrier → k.Carrier) (b : H.Carrier → k.Carrier)
              (z : ((hC_GH.objEquiv Z).complex.mod n).Carrier),
              shift (C := fun d => (((hM_T.objEquiv (Θ.toFun.obj Z)).fiber
                (hT_GH.objEquiv.symm (PUnit.unit, PUnit.unit))).mod d).Carrier) (Int.zero_add n)
                ((hM_T.objEquiv (Θ.toFun.obj Z)).act 0 n
                  (hT_GH.hom0Equiv.symm (pureTensor k G H a b)) (eZ n z)) =
                eZ n (gSum G ((hC_GH.objEquiv Z).complex.mod n) (fun g =>
                  gSum H ((hC_GH.objEquiv Z).complex.mod n) (fun h =>
                    ((hC_GH.objEquiv Z).complex.mod n).smul (k.mul (a g) (b h))
                      ((hC_GH.objEquiv Z).act (hGH.equiv.symm (g, h)) n z)))))) ∧
    -- Part 2 & Part 3: Obstruction for the naive tensor product and positive contrast for
    -- `k = F_3`, `G = H = Z/2Z`: `M = χ_{0,0} ⊕ χ_{1,1}` is a genuine object of `Ch^{G × H}`
    -- (and hence of `Ch^G ⊗̂ Ch^H` via `Θ`), yet is NOT isomorphic to any external tensor
    -- product `X ⊠ Y` of finite-dimensional `Z/2Z`-chain complexes.
    (∃ (GH : FinGroup) (hGH : IsProdFinGroup Z2Group Z2Group GH)
      (M : GChainComplex F3Data GH) (hM : IsCounterexampleM GH hGH M),
      -- Non-degeneracy of `M`: `(1, 0)` fixes `e₀` and negates `e₁ ≠ e₀`.
      (let e0 := hM.deg0Equiv.symm (fun i => if i = ⟨0, by decide⟩ then F3Data.one else F3Data.zero)
       let e1 := hM.deg0Equiv.symm (fun i => if i = ⟨1, by decide⟩ then F3Data.one else F3Data.zero)
       let g10 := hGH.equiv.symm (⟨1, by decide⟩, ⟨0, by decide⟩)
       e0 ≠ e1 ∧ M.act g10 0 e0 = e0 ∧ M.act g10 0 e1 ≠ e1) ∧
      -- No finite-dimensional external tensor product `X ⊠ Y` is isomorphic to `M`.
      (∀ (X Y : FinGChainComplex F3Data Z2Group)
        (XY : GChainComplex F3Data GH),
        IsExtTensorDeg0 F3Data Z2Group Z2Group GH hGH X Y XY →
        GChainIso F3Data GH XY M → False)) := by
  sorry

end OMA.S_mo_309375
