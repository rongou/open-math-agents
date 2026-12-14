import Mathlib.Data.ZMod.Basic

/-!
# MathOverflow 462401: Recovering the C_k-Action of a Cyclic Object from the S^1-Action

Formalization of MathOverflow question 462401 (Bingyu Zhang, Jan 2024):
1. Connes' cyclic category `Lambda` and its k-fold cyclic cover `LambdaK k` via monotone
   periodic maps on `ℤ`, together with the edge subdivision functor `sdFunctor k : LambdaK k → Lambda`
   and the central order-k automorphism `thetaK k` of `LambdaK k`.
2. Well-definedness of the functor `Fun(Lambda^op, C) → Fun(LambdaK^op, C) → Fun(LambdaK^op, C^{BC_k}) → C^{BC_k}`
   sending a cyclic object `X` to `(X([k-1]), X(tau_{k-1}))`.
3. Natural equivalence on invertible cyclic objects (`IsAllIso X`): `X([0])` is a colimit of
   `X|_{Delta^op}`, every cyclic operator `X(tau_n)` is the identity, and `(X([k-1]), X(tau_{k-1}))`
   is naturally isomorphic in `C^{BC_k}` to `(X([0]), id)` (the C_k-restriction of the colimit).
4. Zihong Chen's category `KLambda k = Delta^k ⋊ C_k` and block-concatenation functor
   `j : KLambda k → Lambda` sending the generator at `([0], ..., [0])` to `tau_{k-1}`.
5. Cyclic bar complex of a monoid object `(A, m, u)` in a strict symmetric monoidal category
   with `m : A ⊗ A ≃ A`: automatic triviality of the braiding and cyclic permutation on `A^{\otimes k}`,
   isomorphism `iterMul : A^{\otimes k} ≃ A`, and C_k-equivariant isomorphism between
   `(A^{\otimes k}, bubbleRight)` and `(A, id)`.
-/

namespace OMA.S_mo_462401

/-- A small category with objects in `Type` and morphisms in `Type`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- An isomorphism in a `SmallCat`. -/
structure CatIso (C : SmallCat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp inv hom = C.id X
  inv_hom : C.comp hom inv = C.id Y

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Opposite category of a `SmallCat`. -/
def OpCat (C : SmallCat) : SmallCat where
  Obj := C.Obj
  Hom X Y := C.Hom Y X
  id X := C.id X
  comp g f := C.comp f g
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  comp_assoc h g f := (C.comp_assoc f g h).symm

/-- Opposite functor `F^op : C^op → D^op`. -/
def CatFunctor.op {C D : SmallCat} (F : CatFunctor C D) : CatFunctor (OpCat C) (OpCat D) where
  obj := F.obj
  map f := F.map f
  map_id := F.map_id
  map_comp g f := F.map_comp f g

/-- Composition of functors. -/
def CatFunctor.comp {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) :
    CatFunctor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural transformation between functors. -/
structure CatNatTrans {C D : SmallCat} (F G : CatFunctor C D) where
  app : ∀ X, D.Hom (F.obj X) (G.obj X)
  nat : ∀ {X Y} (f : C.Hom X Y), D.comp (app Y) (F.map f) = D.comp (G.map f) (app X)

/-- Iterated composition of an endomorphism in a `SmallCat`. -/
def endoPow (C : SmallCat) (X : C.Obj) (f : C.Hom X X) : ℕ → C.Hom X X
  | 0 => C.id X
  | n + 1 => C.comp f (endoPow C X f n)

/-- Objects of `C^{BC_k} = Fun(BC_k, C)`: objects of `C` equipped with a C_k-action. -/
structure ActionObj (C : SmallCat) (k : ℕ) where
  obj : C.Obj
  act : C.Hom obj obj
  act_pow : endoPow C obj act k = C.id obj

/-- Morphisms of `C^{BC_k}`: C_k-equivariant morphisms in `C`. -/
def ActionHom (C : SmallCat) (k : ℕ) (X Y : ActionObj C k) : Type :=
  { f : C.Hom X.obj Y.obj // C.comp Y.act f = C.comp f X.act }

/-- The category `C^{BC_k} = Fun(BC_k, C)` of objects with a C_k-action. -/
def ActionCat (C : SmallCat) (k : ℕ) : SmallCat where
  Obj := ActionObj C k
  Hom := ActionHom C k
  id X := ⟨C.id X.obj, by rw [C.comp_id, C.id_comp]⟩
  comp g f := ⟨C.comp g.1 f.1, by
    rw [← C.comp_assoc, g.2, C.comp_assoc, f.2, ← C.comp_assoc]⟩
  id_comp f := Subtype.ext (C.id_comp f.1)
  comp_id f := Subtype.ext (C.comp_id f.1)
  comp_assoc h g f := Subtype.ext (C.comp_assoc h.1 g.1 f.1)

/-- The forgetful functor `C^{BC_k} → C`. -/
def actionForget (C : SmallCat) (k : ℕ) : CatFunctor (ActionCat C k) C where
  obj X := X.obj
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The trivial C_k-action object `(X, id_X)` in `C^{BC_k}`. -/
def trivActionObj (C : SmallCat) (k : ℕ) (X : C.Obj) : ActionObj C k where
  obj := X
  act := C.id X
  act_pow := by
    induction k with
    | zero => rfl
    | succ n ih => exact (C.id_comp _).trans ih

/-- A morphism in the paracyclic category `Lambda_∞`: a monotone periodic map `ℤ → ℤ`. -/
structure ParaMap (m n : ℕ) where
  toFun : ℤ → ℤ
  monotone : ∀ x y : ℤ, x ≤ y → toFun x ≤ toFun y
  periodic : ∀ x : ℤ, toFun (x + (m + 1 : ℕ)) = toFun x + (n + 1 : ℕ)

/-- Identity paracyclic map on `[n]`. -/
def ParaMap.id (n : ℕ) : ParaMap n n where
  toFun x := x
  monotone _ _ h := h
  periodic _ := rfl

/-- Composition of paracyclic maps. -/
def ParaMap.comp {l m n : ℕ} (g : ParaMap m n) (f : ParaMap l m) : ParaMap l n where
  toFun x := g.toFun (f.toFun x)
  monotone _ _ h := g.monotone _ _ (f.monotone _ _ h)
  periodic x := by rw [f.periodic, g.periodic]

/-- The fundamental cyclic shift `tau_n(x) = x + 1` in `Lambda_∞`. -/
def ParaMap.shift (n : ℕ) : ParaMap n n where
  toFun x := x + 1
  monotone _ _ h := Int.add_le_add_right h 1
  periodic x := by omega

/-- The central period shift `theta_n(x) = x + (n + 1)` in `Lambda_∞`. -/
def ParaMap.theta (n : ℕ) : ParaMap n n where
  toFun x := x + (n + 1 : ℕ)
  monotone _ _ h := Int.add_le_add_right h _
  periodic x := by omega

/-- Equivalence relation defining Connes' cyclic category `Lambda = Lambda_∞ / (theta = id)`. -/
def CyclicRel (m n : ℕ) (f g : ParaMap m n) : Prop :=
  ∃ c : ℤ, ∀ x : ℤ, g.toFun x = f.toFun x + c * (n + 1 : ℕ)

/-- Equivalence relation defining the k-fold cyclic cover `Lambda_k = Lambda_∞ / (theta^k = id)`. -/
def CyclicKRel (k m n : ℕ) (f g : ParaMap m n) : Prop :=
  ∃ c : ℤ, ∀ x : ℤ, g.toFun x = f.toFun x + c * (k * (n + 1) : ℕ)

/-- Setoid for morphisms in `Lambda`. -/
def cyclicSetoid (m n : ℕ) : Setoid (ParaMap m n) where
  r := CyclicRel m n
  iseqv :=
    ⟨fun _ => ⟨0, fun _ => by simp⟩,
     fun ⟨c, hc⟩ => ⟨-c, fun x => by rw [hc x, neg_mul]; omega⟩,
     fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, fun x => by rw [h₂ x, h₁ x, add_mul]; omega⟩⟩

/-- Setoid for morphisms in `Lambda_k`. -/
def cyclicKSetoid (k m n : ℕ) : Setoid (ParaMap m n) where
  r := CyclicKRel k m n
  iseqv :=
    ⟨fun _ => ⟨0, fun _ => by simp⟩,
     fun ⟨c, hc⟩ => ⟨-c, fun x => by rw [hc x, neg_mul]; omega⟩,
     fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, fun x => by rw [h₂ x, h₁ x, add_mul]; omega⟩⟩

/-- Connes' cyclic category `Lambda`. -/
def Lambda : SmallCat where
  Obj := ℕ
  Hom m n := Quotient (cyclicSetoid m n)
  id n := Quotient.mk (cyclicSetoid n n) (ParaMap.id n)
  comp {l m n} g f := Quotient.liftOn₂ g f
    (fun g' f' => Quotient.mk (cyclicSetoid l n) (ParaMap.comp g' f'))
    (fun g₁ f₁ g₂ f₂ ⟨cg, hcg⟩ ⟨cf, hcf⟩ => Quotient.sound ⟨cg + cf, fun x => by
      have pz : ∀ {a b : ℕ} (p : ParaMap a b) (x c : ℤ),
          p.toFun (x + c * (a + 1 : ℕ)) = p.toFun x + c * (b + 1 : ℕ) := by
        intro a b p x c
        induction c using Int.induction_on with
        | zero => simp
        | succ i ih =>
            have h1 : x + (↑i + 1) * (a + 1 : ℕ) = (x + ↑i * (a + 1 : ℕ)) + (a + 1 : ℕ) := by
              rw [add_mul, one_mul, add_assoc]
            rw [h1, p.periodic, ih, add_mul, one_mul, add_assoc]
        | pred i ih =>
            have h1 : x + (-↑i - 1) * (a + 1 : ℕ) + (a + 1 : ℕ) = x + (-↑i) * (a + 1 : ℕ) := by
              rw [sub_mul, one_mul]; omega
            have h2 := p.periodic (x + (-↑i - 1) * (a + 1 : ℕ))
            rw [h1, ih] at h2
            have hsub : (-(i : ℤ) - 1) * ((b + 1 : ℕ) : ℤ) = (-(i : ℤ)) * ((b + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) := by
              rw [sub_mul, one_mul]
            omega
      change g₂.toFun (f₂.toFun x) = g₁.toFun (f₁.toFun x) + (cg + cf) * (n + 1 : ℕ)
      rw [hcg, hcf, pz g₁, add_mul]
      omega⟩)
  id_comp f := Quotient.inductionOn f fun _ => Quotient.sound ⟨0, fun _ => by simp [ParaMap.comp, ParaMap.id]⟩
  comp_id f := Quotient.inductionOn f fun _ => Quotient.sound ⟨0, fun _ => by simp [ParaMap.comp, ParaMap.id]⟩
  comp_assoc h g f := Quotient.inductionOn₃ h g f fun _ _ _ =>
    Quotient.sound ⟨0, fun _ => by simp [ParaMap.comp]⟩

/-- The k-fold cyclic category `Lambda_k = Lambda_∞ / (theta^k = id)`. -/
def LambdaK (k : ℕ) : SmallCat where
  Obj := ℕ
  Hom m n := Quotient (cyclicKSetoid k m n)
  id n := Quotient.mk (cyclicKSetoid k n n) (ParaMap.id n)
  comp {l m n} g f := Quotient.liftOn₂ g f
    (fun g' f' => Quotient.mk (cyclicKSetoid k l n) (ParaMap.comp g' f'))
    (fun g₁ f₁ g₂ f₂ ⟨cg, hcg⟩ ⟨cf, hcf⟩ => Quotient.sound ⟨cg + cf, fun x => by
      have pz : ∀ {a b : ℕ} (p : ParaMap a b) (x c : ℤ),
          p.toFun (x + c * (a + 1 : ℕ)) = p.toFun x + c * (b + 1 : ℕ) := by
        intro a b p x c
        induction c using Int.induction_on with
        | zero => simp
        | succ i ih =>
            have h1 : x + (↑i + 1) * (a + 1 : ℕ) = (x + ↑i * (a + 1 : ℕ)) + (a + 1 : ℕ) := by
              rw [add_mul, one_mul, add_assoc]
            rw [h1, p.periodic, ih, add_mul, one_mul, add_assoc]
        | pred i ih =>
            have h1 : x + (-↑i - 1) * (a + 1 : ℕ) + (a + 1 : ℕ) = x + (-↑i) * (a + 1 : ℕ) := by
              rw [sub_mul, one_mul]; omega
            have h2 := p.periodic (x + (-↑i - 1) * (a + 1 : ℕ))
            rw [h1, ih] at h2
            have hsub : (-(i : ℤ) - 1) * ((b + 1 : ℕ) : ℤ) = (-(i : ℤ)) * ((b + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) := by
              rw [sub_mul, one_mul]
            omega
      change g₂.toFun (f₂.toFun x) = g₁.toFun (f₁.toFun x) + (cg + cf) * (k * (n + 1) : ℕ)
      rw [hcg, hcf]
      have hmul : cf * (k * (m + 1) : ℕ) = (cf * (k : ℤ)) * (m + 1 : ℕ) := by
        rw [Nat.cast_mul, mul_assoc]
      rw [hmul, pz g₁, Nat.cast_mul, mul_assoc, add_mul]
      omega⟩)
  id_comp f := Quotient.inductionOn f fun _ => Quotient.sound ⟨0, fun _ => by simp [ParaMap.comp, ParaMap.id]⟩
  comp_id f := Quotient.inductionOn f fun _ => Quotient.sound ⟨0, fun _ => by simp [ParaMap.comp, ParaMap.id]⟩
  comp_assoc h g f := Quotient.inductionOn₃ h g f fun _ _ _ =>
    Quotient.sound ⟨0, fun _ => by simp [ParaMap.comp]⟩

/-- The cyclic generator `tau_n` in `Aut_Lambda([n])`. -/
def tauGen (n : ℕ) : Lambda.Hom n n :=
  Quotient.mk (cyclicSetoid n n) (ParaMap.shift n)

/-- The central order-k automorphism `theta_n` in `Aut_{Lambda_k}([n])`. -/
def thetaK (k n : ℕ) : (LambdaK k).Hom n n :=
  Quotient.mk (cyclicKSetoid k n n) (ParaMap.theta n)

/-- Edge subdivision `sd_k : Lambda_k → Lambda`, sending `[n] ↦ [k(n+1) - 1]`. -/
def sdFunctor (k : ℕ) [NeZero k] : CatFunctor (LambdaK k) Lambda where
  obj (n : ℕ) := k * (n + 1) - 1
  map {m n : ℕ} f := Quotient.liftOn f
    (fun f' => Quotient.mk (cyclicSetoid (k * (m + 1) - 1) (k * (n + 1) - 1))
      ⟨f'.toFun, f'.monotone, fun x => by
        have pz : ∀ {a b : ℕ} (p : ParaMap a b) (x c : ℤ),
            p.toFun (x + c * (a + 1 : ℕ)) = p.toFun x + c * (b + 1 : ℕ) := by
          intro a b p x c
          induction c using Int.induction_on with
          | zero => simp
          | succ i ih =>
              have h1 : x + (↑i + 1) * (a + 1 : ℕ) = (x + ↑i * (a + 1 : ℕ)) + (a + 1 : ℕ) := by
                rw [add_mul, one_mul, add_assoc]
              rw [h1, p.periodic, ih, add_mul, one_mul, add_assoc]
          | pred i ih =>
              have h1 : x + (-↑i - 1) * (a + 1 : ℕ) + (a + 1 : ℕ) = x + (-↑i) * (a + 1 : ℕ) := by
                rw [sub_mul, one_mul]; omega
              have h2 := p.periodic (x + (-↑i - 1) * (a + 1 : ℕ))
              rw [h1, ih] at h2
              have hsub : (-(i : ℤ) - 1) * ((b + 1 : ℕ) : ℤ) = (-(i : ℤ)) * ((b + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) := by
                rw [sub_mul, one_mul]
              omega
        have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
        have hkm : k * (m + 1) - 1 + 1 = k * (m + 1) := Nat.sub_add_cancel (Nat.mul_pos hk (Nat.succ_pos m))
        have hkn : k * (n + 1) - 1 + 1 = k * (n + 1) := Nat.sub_add_cancel (Nat.mul_pos hk (Nat.succ_pos n))
        rw [hkm, hkn, Nat.cast_mul, Nat.cast_mul, pz f']⟩)
    (fun f₁ f₂ ⟨c, hc⟩ => Quotient.sound ⟨c, fun x => by
      change f₂.toFun x = f₁.toFun x + c * (k * (n + 1) - 1 + 1 : ℕ)
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
      have hkn : k * (n + 1) - 1 + 1 = k * (n + 1) := Nat.sub_add_cancel (Nat.mul_pos hk (Nat.succ_pos n))
      rw [hkn]
      exact hc x⟩)
  map_id _ := Quotient.sound ⟨0, fun _ => by simp [ParaMap.id]⟩
  map_comp g f := Quotient.inductionOn₂ g f fun _ _ =>
    Quotient.sound ⟨0, fun _ => by simp [ParaMap.comp]⟩

/-- A morphism in the simplex category `Delta`: a monotone map `Fin (m + 1) → Fin (n + 1)`. -/
structure DeltaMap (m n : ℕ) where
  toFun : Fin (m + 1) → Fin (n + 1)
  monotone : ∀ i j : Fin (m + 1), i ≤ j → toFun i ≤ toFun j

/-- Identity morphism in `Delta`. -/
def DeltaMap.id (n : ℕ) : DeltaMap n n where
  toFun i := i
  monotone _ _ h := h

/-- Composition in `Delta`. -/
def DeltaMap.comp {l m n : ℕ} (g : DeltaMap m n) (f : DeltaMap l m) : DeltaMap l n where
  toFun i := g.toFun (f.toFun i)
  monotone _ _ h := g.monotone _ _ (f.monotone _ _ h)

/-- The simplex category `Delta`. -/
def Delta : SmallCat where
  Obj := ℕ
  Hom := DeltaMap
  id := DeltaMap.id
  comp g f := DeltaMap.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Underlying paracyclic map of a simplicial map `f : [m] → [n]`. -/
def deltaToPara {m n : ℕ} (f : DeltaMap m n) : ParaMap m n where
  toFun x :=
    let q := x / (m + 1 : ℕ)
    let r : ℕ := (x % (m + 1 : ℕ)).toNat
    have hr : r < m + 1 := by
      have hpos : (0 : ℤ) < (m + 1 : ℕ) := Int.natCast_pos.mpr (Nat.succ_pos m)
      have hlt : x % (m + 1 : ℕ) < (m + 1 : ℕ) := Int.emod_lt_of_pos x hpos
      have hnn : 0 ≤ x % (m + 1 : ℕ) := Int.emod_nonneg x (ne_of_gt hpos)
      omega
    q * (n + 1 : ℕ) + (f.toFun ⟨r, hr⟩).val
  monotone x y hxy := by
    dsimp only
    have hpos : (0 : ℤ) < (m + 1 : ℕ) := Int.natCast_pos.mpr (Nat.succ_pos m)
    have hqx : x / (m + 1 : ℕ) ≤ y / (m + 1 : ℕ) := Int.ediv_le_ediv hpos hxy
    have hrx_nn : 0 ≤ x % (m + 1 : ℕ) := Int.emod_nonneg x (ne_of_gt hpos)
    have hry_nn : 0 ≤ y % (m + 1 : ℕ) := Int.emod_nonneg y (ne_of_gt hpos)
    have hrx_lt : x % (m + 1 : ℕ) < (m + 1 : ℕ) := Int.emod_lt_of_pos x hpos
    have hry_lt : y % (m + 1 : ℕ) < (m + 1 : ℕ) := Int.emod_lt_of_pos y hpos
    by_cases hq : x / (m + 1 : ℕ) = y / (m + 1 : ℕ)
    · rw [hq]
      have hrem : x % (m + 1 : ℕ) ≤ y % (m + 1 : ℕ) := by
        have hx := Int.emod_add_mul_ediv x (m + 1 : ℕ)
        have hy := Int.emod_add_mul_ediv y (m + 1 : ℕ)
        rw [hq] at hx
        omega
      have hle : (⟨(x % (m + 1 : ℕ)).toNat, by omega⟩ : Fin (m + 1)) ≤
          ⟨(y % (m + 1 : ℕ)).toNat, by omega⟩ := by
        show (x % (m + 1 : ℕ)).toNat ≤ (y % (m + 1 : ℕ)).toNat
        omega
      have hf := f.monotone _ _ hle
      have hf' : (f.toFun ⟨(x % (m + 1 : ℕ)).toNat, by omega⟩).val ≤
          (f.toFun ⟨(y % (m + 1 : ℕ)).toNat, by omega⟩).val := hf
      omega
    · have hqlt : x / (m + 1 : ℕ) + 1 ≤ y / (m + 1 : ℕ) := by omega
      have hfx_lt : (f.toFun ⟨(x % (m + 1 : ℕ)).toNat, by omega⟩).val < n + 1 :=
        (f.toFun _).isLt
      have hmul : (x / (m + 1 : ℕ) + 1) * (n + 1 : ℕ) ≤ (y / (m + 1 : ℕ)) * (n + 1 : ℕ) :=
        Int.mul_le_mul_of_nonneg_right hqlt (Int.natCast_nonneg _)
      rw [add_mul, one_mul] at hmul
      omega
  periodic x := by
    dsimp only
    have hpos : (0 : ℤ) < (m + 1 : ℕ) := Int.natCast_pos.mpr (Nat.succ_pos m)
    have hdiv : (x + (m + 1 : ℕ)) / (m + 1 : ℕ) = x / (m + 1 : ℕ) + 1 := by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (ne_of_gt hpos)]
    have hmod : (x + (m + 1 : ℕ)) % (m + 1 : ℕ) = x % (m + 1 : ℕ) :=
      Int.add_emod_right x _
    simp only [hdiv, hmod, add_mul, one_mul]
    omega

/-- The standard inclusion `Delta ↪ Lambda`. -/
def deltaToLambda : CatFunctor Delta Lambda where
  obj (n : ℕ) := n
  map {m n : ℕ} f := Quotient.mk (cyclicSetoid m n) (deltaToPara f)
  map_id (n : ℕ) := Quotient.sound ⟨0, fun x => by
    have hpos : (0 : ℤ) < (n + 1 : ℕ) := Int.natCast_pos.mpr (Nat.succ_pos n)
    have hnn : 0 ≤ x % (n + 1 : ℕ) := Int.emod_nonneg x (ne_of_gt hpos)
    have hdiv := Int.emod_add_mul_ediv x (n + 1 : ℕ)
    change x = (x / (n + 1 : ℕ)) * (n + 1 : ℕ) + ((x % (n + 1 : ℕ)).toNat : ℤ) + 0 * (n + 1 : ℕ)
    rw [mul_comm] at hdiv
    omega⟩
  map_comp {l m n : ℕ} g f := Quotient.sound ⟨0, fun x => by
    have hposl : (0 : ℤ) < (l + 1 : ℕ) := Int.natCast_pos.mpr (Nat.succ_pos l)
    have hposm : (0 : ℤ) < (m + 1 : ℕ) := Int.natCast_pos.mpr (Nat.succ_pos m)
    have hnnl : 0 ≤ x % (l + 1 : ℕ) := Int.emod_nonneg x (ne_of_gt hposl)
    have hltl : x % (l + 1 : ℕ) < (l + 1 : ℕ) := Int.emod_lt_of_pos x hposl
    let fx := f.toFun ⟨(x % (l + 1 : ℕ)).toNat, by omega⟩
    have hfx_lt : (fx.val : ℤ) < (m + 1 : ℕ) := Int.ofNat_lt.mpr fx.isLt
    have hfx_nn : (0 : ℤ) ≤ (fx.val : ℤ) := Int.natCast_nonneg _
    have hdiv : ((x / (l + 1 : ℕ)) * (m + 1 : ℕ) + (fx.val : ℤ)) / (m + 1 : ℕ) = x / (l + 1 : ℕ) := by
      rw [mul_comm, Int.mul_add_ediv_left _ _ (ne_of_gt hposm), Int.ediv_eq_zero_of_lt hfx_nn hfx_lt, add_zero]
    have hmod : ((x / (l + 1 : ℕ)) * (m + 1 : ℕ) + (fx.val : ℤ)) % (m + 1 : ℕ) = (fx.val : ℤ) := by
      rw [mul_comm, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hfx_nn hfx_lt]
    change (((x / (l + 1 : ℕ)) * (m + 1 : ℕ) + (fx.val : ℤ)) / (m + 1 : ℕ)) * (n + 1 : ℕ) +
        (g.toFun ⟨(((x / (l + 1 : ℕ)) * (m + 1 : ℕ) + (fx.val : ℤ)) % (m + 1 : ℕ)).toNat, by omega⟩).val =
      (x / (l + 1 : ℕ)) * (n + 1 : ℕ) + (g.toFun fx).val + 0 * (n + 1 : ℕ)
    simp only [hdiv, hmod, Int.toNat_natCast, Fin.eta, zero_mul, add_zero]⟩

/-- Morphisms in Zihong Chen's k-fold category `kLambda = Delta^k ⋊ C_k`. -/
structure KLambdaHom (k : ℕ) (m n : ZMod k → ℕ) where
  shift : ZMod k
  maps : ∀ r : ZMod k, DeltaMap (m r) (n (r + shift))

/-- Cast a `DeltaMap` along equalities of endpoints. -/
def DeltaMap.cast {a b b' : ℕ} (hb : b = b') (f : DeltaMap a b) : DeltaMap a b' :=
  hb ▸ f

/-- Zihong Chen's category `kLambda = Delta^k ⋊ C_k` for `k ≥ 1`. -/
def KLambda (k : ℕ) : SmallCat where
  Obj := ZMod k → ℕ
  Hom := KLambdaHom k
  id n := ⟨0, fun r => (DeltaMap.id (n r)).cast (congrArg n (add_zero r).symm)⟩
  comp g f := ⟨f.shift + g.shift, fun r =>
    (DeltaMap.comp (g.maps (r + f.shift)) (f.maps r)).cast
      (congrArg _ (add_assoc r f.shift g.shift))⟩
  id_comp {m n} f := by
    cases f with
    | mk s maps =>
      have hkl_ext : ∀ {m' n' : ZMod k → ℕ} {f' g' : KLambdaHom k m' n'},
          f'.shift = g'.shift → HEq f'.maps g'.maps → f' = g' := by
        intro _ _ f' g' hs hm; cases f'; cases g'; dsimp at hs; subst hs; subst hm; rfl
      have hcast_val : ∀ {a b b' : ℕ} (hb : b = b') (u : DeltaMap a b) (i : Fin (a + 1)),
          ((u.cast hb).toFun i).val = (u.toFun i).val := by
        intro _ _ _ hb _ _; subst hb; rfl
      have hheq : ∀ {a b b' : ℕ} (hb : b = b') (u : DeltaMap a b) (v : DeltaMap a b'),
          (∀ i : Fin (a + 1), (u.toFun i).val = (v.toFun i).val) → HEq u v := by
        intro _ _ _ hb u v h; subst hb; apply heq_of_eq; cases u; cases v
        congr 1; funext i; exact Fin.ext (h i)
      refine hkl_ext (add_zero s) ?_
      refine Function.hfunext rfl fun r₁ r₂ hr => ?_
      subst hr
      refine hheq (congrArg n (congrArg (r₁ + ·) (add_zero s))) _ _ fun i => ?_
      rw [hcast_val]; exact hcast_val _ _ _
  comp_id {m n} f := by
    cases f with
    | mk s maps =>
      have hkl_ext : ∀ {m' n' : ZMod k → ℕ} {f' g' : KLambdaHom k m' n'},
          f'.shift = g'.shift → HEq f'.maps g'.maps → f' = g' := by
        intro _ _ f' g' hs hm; cases f'; cases g'; dsimp at hs; subst hs; subst hm; rfl
      have hcast_val : ∀ {a b b' : ℕ} (hb : b = b') (u : DeltaMap a b) (i : Fin (a + 1)),
          ((u.cast hb).toFun i).val = (u.toFun i).val := by
        intro _ _ _ hb _ _; subst hb; rfl
      have hheq : ∀ {a b b' : ℕ} (hb : b = b') (u : DeltaMap a b) (v : DeltaMap a b'),
          (∀ i : Fin (a + 1), (u.toFun i).val = (v.toFun i).val) → HEq u v := by
        intro _ _ _ hb u v h; subst hb; apply heq_of_eq; cases u; cases v
        congr 1; funext i; exact Fin.ext (h i)
      have happly : ∀ {a b : ZMod k} (hab : a = b)
          (g : ∀ x, DeltaMap (m x) (n (x + s)))
          (i : Fin (m a + 1)) (j : Fin (m b + 1)),
          i.val = j.val → ((g a).toFun i).val = ((g b).toFun j).val := by
        intro a b hab g i j hij; subst hab; rw [Fin.ext hij]
      refine hkl_ext (zero_add s) ?_
      refine Function.hfunext rfl fun r₁ r₂ hr => ?_
      subst hr
      refine hheq (congrArg n (congrArg (r₁ + ·) (zero_add s))) _ _ fun i => ?_
      rw [hcast_val]
      exact happly (add_zero r₁) maps _ i (hcast_val _ (DeltaMap.id (m r₁)) i)
  comp_assoc {l m n p} h g f := by
    cases f with | mk sf mf =>
    cases g with | mk sg mg =>
    cases h with | mk sh mh =>
      have hkl_ext : ∀ {m' n' : ZMod k → ℕ} {f' g' : KLambdaHom k m' n'},
          f'.shift = g'.shift → HEq f'.maps g'.maps → f' = g' := by
        intro _ _ f' g' hs hm; cases f'; cases g'; dsimp at hs; subst hs; subst hm; rfl
      have hcast_val : ∀ {a b b' : ℕ} (hb : b = b') (u : DeltaMap a b) (i : Fin (a + 1)),
          ((u.cast hb).toFun i).val = (u.toFun i).val := by
        intro _ _ _ hb _ _; subst hb; rfl
      have hheq : ∀ {a b b' : ℕ} (hb : b = b') (u : DeltaMap a b) (v : DeltaMap a b'),
          (∀ i : Fin (a + 1), (u.toFun i).val = (v.toFun i).val) → HEq u v := by
        intro _ _ _ hb u v h; subst hb; apply heq_of_eq; cases u; cases v
        congr 1; funext i; exact Fin.ext (h i)
      have happly : ∀ {a b : ZMod k} (hab : a = b)
          (u : ∀ x, DeltaMap (n x) (p (x + sh)))
          (i : Fin (n a + 1)) (j : Fin (n b + 1)),
          i.val = j.val → ((u a).toFun i).val = ((u b).toFun j).val := by
        intro a b hab u i j hij; subst hab; rw [Fin.ext hij]
      refine hkl_ext (add_assoc sf sg sh).symm ?_
      refine Function.hfunext rfl fun r₁ r₂ hr => ?_
      subst hr
      refine hheq (congrArg p (congrArg (r₁ + ·) (add_assoc sf sg sh).symm)) _ _ fun i => ?_
      rw [hcast_val, hcast_val]
      change (((DeltaMap.comp (mh ((r₁ + sf) + sg)) (mg (r₁ + sf))).cast _).toFun ((mf r₁).toFun i)).val =
        ((mh (r₁ + (sf + sg))).toFun (((DeltaMap.comp (mg (r₁ + sf)) (mf r₁)).cast _).toFun i)).val
      rw [hcast_val]
      exact happly (add_assoc r₁ sf sg) mh _ _ (hcast_val _ (DeltaMap.comp (mg (r₁ + sf)) (mf r₁)) i).symm

/-- The C_k-generator `(1, id)` on `([0], ..., [0])` in `KLambda k`. -/
def kLambdaGen (k : ℕ) : (KLambda k).Hom (fun (_ : ZMod k) => (0 : ℕ)) (fun (_ : ZMod k) => (0 : ℕ)) where
  shift := 1
  maps _ := DeltaMap.id 0

/-- A cyclic object `X : Lambda^op → C` sends every morphism to an isomorphism. -/
def IsAllIso {C : SmallCat} (X : CatFunctor (OpCat Lambda) C) : Prop :=
  ∀ {m n : ℕ} (f : Lambda.Hom n m),
    ∃ inv : C.Hom (X.obj n) (X.obj m),
      C.comp inv (X.map f) = C.id (X.obj m) ∧ C.comp (X.map f) inv = C.id (X.obj n)

/-- Universal property of a colimit of `X|_{Delta^op}` in `C`. -/
def IsColimitDelta {C : SmallCat} (X : CatFunctor (OpCat Lambda) C)
    (L : C.Obj) (ι : ∀ n : ℕ, C.Hom (X.obj n) L) : Prop :=
  (∀ {m n : ℕ} (f : Delta.Hom n m), C.comp (ι n) (X.map (deltaToLambda.map f)) = ι m) ∧
  ∀ (Z : C.Obj) (c : ∀ n : ℕ, C.Hom (X.obj n) Z),
    (∀ {m n : ℕ} (f : Delta.Hom n m), C.comp (c n) (X.map (deltaToLambda.map f)) = c m) →
    ∃! u : C.Hom L Z, ∀ n : ℕ, C.comp u (ι n) = c n

/-- Transport of morphisms along object equalities in a `SmallCat`. -/
def eqToHom {C : SmallCat} {X Y : C.Obj} (h : X = Y) : C.Hom X Y :=
  h ▸ C.id X

/-- A strict symmetric monoidal category. -/
structure StrictSymMonCat where
  cat : SmallCat
  unit : cat.Obj
  tensorObj : cat.Obj → cat.Obj → cat.Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂}, cat.Hom X₁ Y₁ → cat.Hom X₂ Y₂ →
    cat.Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensorHom_id : ∀ X Y, tensorHom (cat.id X) (cat.id Y) = cat.id (tensorObj X Y)
  tensorHom_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂}
    (g₁ : cat.Hom Y₁ Z₁) (f₁ : cat.Hom X₁ Y₁) (g₂ : cat.Hom Y₂ Z₂) (f₂ : cat.Hom X₂ Y₂),
    tensorHom (cat.comp g₁ f₁) (cat.comp g₂ f₂) =
      cat.comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  unit_tensorObj : ∀ X, tensorObj unit X = X
  tensorObj_unit : ∀ X, tensorObj X unit = X
  tensorObj_assoc : ∀ X Y Z, tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  braid : ∀ X Y, cat.Hom (tensorObj X Y) (tensorObj Y X)
  braid_natural : ∀ {X₁ Y₁ X₂ Y₂} (f : cat.Hom X₁ Y₁) (g : cat.Hom X₂ Y₂),
    cat.comp (braid Y₁ Y₂) (tensorHom f g) = cat.comp (tensorHom g f) (braid X₁ X₂)
  braid_unit_left : ∀ X,
    cat.comp (eqToHom (tensorObj_unit X)) (braid unit X) = eqToHom (unit_tensorObj X)

/-- A unital monoid object `(A, m, u)` in a `StrictSymMonCat`. -/
structure MonoidObj (M : StrictSymMonCat) where
  obj : M.cat.Obj
  mul : M.cat.Hom (M.tensorObj obj obj) obj
  one : M.cat.Hom M.unit obj
  one_mul : M.cat.comp mul (M.tensorHom one (M.cat.id obj)) = eqToHom (M.unit_tensorObj obj)
  mul_one : M.cat.comp mul (M.tensorHom (M.cat.id obj) one) = eqToHom (M.tensorObj_unit obj)

/-- Iterated left-associated tensor powers `A^{\otimes n}` in `M`. -/
def tensorPow (M : StrictSymMonCat) (A : M.cat.Obj) : ℕ → M.cat.Obj
  | 0 => M.unit
  | n + 1 => M.tensorObj (tensorPow M A n) A

/-- Iterated multiplication `m^{(k)} : A^{\otimes (k+1)} → A`. -/
def iterMul (M : StrictSymMonCat) (A : MonoidObj M) :
    ∀ k : ℕ, M.cat.Hom (tensorPow M A.obj (k + 1)) A.obj
  | 0 => eqToHom (M.unit_tensorObj A.obj)
  | k + 1 => M.cat.comp A.mul (M.tensorHom (iterMul M A k) (M.cat.id A.obj))

/-- Cyclic permutation moving the rightmost factor of `A^{\otimes (k+1)}` to the front. -/
def bubbleRight (M : StrictSymMonCat) (A : M.cat.Obj) :
    ∀ k : ℕ, M.cat.Hom (tensorPow M A (k + 1)) (tensorPow M A (k + 1))
  | 0 => M.cat.id (tensorPow M A 1)
  | k + 1 =>
      let swapLast : M.cat.Hom (tensorPow M A (k + 2)) (tensorPow M A (k + 2)) :=
        M.cat.comp (eqToHom (M.tensorObj_assoc (tensorPow M A k) A A).symm)
          (M.cat.comp (M.tensorHom (M.cat.id (tensorPow M A k)) (M.braid A A))
            (eqToHom (M.tensorObj_assoc (tensorPow M A k) A A)))
      M.cat.comp (M.tensorHom (bubbleRight M A k) (M.cat.id A)) swapLast

/-- Main theorem for MathOverflow 462401:
1. Edge subdivision `sd_k : Lambda_k → Lambda` and the central order-k automorphism `theta_k`
   induce a well-defined functor `Phi_k : Fun(Lambda^op, C) → C^{BC_k}` sending `X` to
   `(X([k-1]), X(tau_{k-1}))`.
2. When all morphisms in `X : Lambda^op → C` are isomorphisms, `X([0])` is a colimit of
   `X|_{Delta^op}`, every `X(tau_n)` is the identity, and `Phi_k(X)` is naturally isomorphic
   in `C^{BC_k}` to `(X([0]), id)` (the C_k-restriction of the colimit).
3. Zihong Chen's category `kLambda = Delta^k ⋊ C_k` admits a functor `j : kLambda → Lambda`
   mapping `([0], ..., [0])` to `[k-1]` and its C_k-generator to `tau_{k-1}`.
4. For any monoid object `(A, m, u)` in a strict symmetric monoidal category with `m : A ⊗ A ≃ A`,
   the braiding `braid A A` and cyclic permutation `bubbleRight` are identities, `iterMul` is an
   isomorphism `A^{\otimes k} ≃ A`, and there is a cyclic bar object `Bcyc : Lambda^op → M.cat`
   with `Bcyc([n]) = A^{\otimes (n+1)}` and `Bcyc(tau_n) = bubbleRight` whose `Phi_k`-image is
   isomorphic in `M.cat^{BC_k}` to `(A, id_A)` via `iterMul`. -/
theorem main :
    (∀ (k : ℕ) [NeZero k],
      (∀ n : ℕ, endoPow (LambdaK k) n (thetaK k n) k = (LambdaK k).id n) ∧
      (∀ {m n : ℕ} (f : (LambdaK k).Hom m n),
        (LambdaK k).comp (thetaK k n) f = (LambdaK k).comp f (thetaK k m)) ∧
      (∃ h0 : (sdFunctor k).obj (0 : ℕ) = k - 1,
        (sdFunctor k).map (thetaK k 0) =
          Lambda.comp (eqToHom h0.symm) (Lambda.comp (tauGen (k - 1)) (eqToHom h0))) ∧
      (∀ (C : SmallCat),
        ∃ (lift : CatFunctor (OpCat (LambdaK k)) C →
            CatFunctor (OpCat (LambdaK k)) (ActionCat C k))
          (phiObj : CatFunctor (OpCat Lambda) C → ActionObj C k)
          (phiMap : ∀ {X Y : CatFunctor (OpCat Lambda) C},
            CatNatTrans X Y → (ActionCat C k).Hom (phiObj X) (phiObj Y)),
          (∀ Y, (actionForget C k).comp (lift Y) = Y) ∧
          (∀ Y (n : ℕ), ∃ hobj : ((lift Y).obj n).obj = Y.obj n,
            ((lift Y).obj n).act =
              C.comp (eqToHom hobj.symm) (C.comp (Y.map (thetaK k n)) (eqToHom hobj))) ∧
          (∀ X, phiObj X = (lift (X.comp (sdFunctor k).op)).obj (0 : ℕ)) ∧
          (∀ X, ∃ hobj : (phiObj X).obj = X.obj (k - 1),
            (phiObj X).act =
              C.comp (eqToHom hobj.symm)
                (C.comp (X.map (tauGen (k - 1))) (eqToHom hobj))) ∧
          (∀ {X Y} (α : CatNatTrans X Y),
            HEq (phiMap α).1 (α.app (k - 1))))) ∧
    (∀ (k : ℕ) [NeZero k] (C : SmallCat),
      (∀ (X : CatFunctor (OpCat Lambda) C), IsAllIso X →
        (∃ ι : ∀ n : ℕ, C.Hom (X.obj n) (X.obj (0 : ℕ)), IsColimitDelta X (X.obj (0 : ℕ)) ι) ∧
        (∀ n : ℕ, X.map (tauGen n) = C.id (X.obj n))) ∧
      (∃ (η : ∀ (X : CatFunctor (OpCat Lambda) C) (_ : IsAllIso X),
          PSigma fun (hpow : endoPow C (X.obj (k - 1)) (X.map (tauGen (k - 1))) k = C.id (X.obj (k - 1))) =>
            CatIso (ActionCat C k)
              ⟨X.obj (k - 1), X.map (tauGen (k - 1)), hpow⟩
              (trivActionObj C k (X.obj (0 : ℕ)))),
        ∀ {X Y : CatFunctor (OpCat Lambda) C} (hX : IsAllIso X) (hY : IsAllIso Y)
          (α : CatNatTrans X Y),
          C.comp (α.app (0 : ℕ)) (η X hX).2.hom.1 = C.comp (η Y hY).2.hom.1 (α.app (k - 1)))) ∧
    (∀ (k : ℕ) [NeZero k],
      ∃ (j : CatFunctor (KLambda k) Lambda) (h0 : j.obj (fun (_ : ZMod k) => (0 : ℕ)) = k - 1),
        j.map (kLambdaGen k) =
          Lambda.comp (eqToHom h0.symm) (Lambda.comp (tauGen (k - 1)) (eqToHom h0))) ∧
    (∀ (M : StrictSymMonCat) (A : MonoidObj M)
      (_ : ∃ inv : M.cat.Hom A.obj (M.tensorObj A.obj A.obj),
        M.cat.comp inv A.mul = M.cat.id (M.tensorObj A.obj A.obj) ∧
        M.cat.comp A.mul inv = M.cat.id A.obj)
      (k : ℕ) [NeZero k],
      M.braid A.obj A.obj = M.cat.id (M.tensorObj A.obj A.obj) ∧
      bubbleRight M A.obj (k - 1) = M.cat.id (tensorPow M A.obj (k - 1 + 1)) ∧
      (∃ inv : M.cat.Hom A.obj (tensorPow M A.obj (k - 1 + 1)),
        M.cat.comp inv (iterMul M A (k - 1)) = M.cat.id (tensorPow M A.obj (k - 1 + 1)) ∧
        M.cat.comp (iterMul M A (k - 1)) inv = M.cat.id A.obj) ∧
      ∃ (Bcyc : CatFunctor (OpCat Lambda) M.cat)
        (hpow : endoPow M.cat (tensorPow M A.obj (k - 1 + 1)) (bubbleRight M A.obj (k - 1)) k =
          M.cat.id (tensorPow M A.obj (k - 1 + 1)))
        (iso : CatIso (ActionCat M.cat k)
          ⟨tensorPow M A.obj (k - 1 + 1), bubbleRight M A.obj (k - 1), hpow⟩
          (trivActionObj M.cat k A.obj)),
        (∀ n : ℕ, Bcyc.obj n = tensorPow M A.obj (n + 1)) ∧
        (∀ n : ℕ, ∃ hn : Bcyc.obj n = tensorPow M A.obj (n + 1),
          Bcyc.map (tauGen n) =
            M.cat.comp (eqToHom hn.symm) (M.cat.comp (bubbleRight M A.obj n) (eqToHom hn))) ∧
        IsAllIso Bcyc ∧
        iso.hom.1 = iterMul M A (k - 1)) := by
  sorry

end OMA.S_mo_462401
