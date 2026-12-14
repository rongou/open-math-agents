import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Quotient.Basic

open scoped TensorProduct

namespace OMA.S_mo_390211

/-!
# Homotopy Coherent G-Action on the Tensor Product of Chain Complexes (mo-390211)

Given a commutative ring k, a group G, and non-negatively graded chain complexes C1, C2 over k
equipped with homotopy coherent G-actions (in the sense of Cordier / cobar-bar resolution),
we formalize the tensor product chain complex C1 ⊗_k C2, the induced homotopy coherent G-action
at all degrees n >= 0, preservation of strict normalization, and compatibility with the diagonal
G-action on homology via the Kunneth map.
-/

structure NonNegChainComplex (k : Type) [CommRing k] where
  obj : Nat → Type
  instAdd : ∀ m, AddCommGroup (obj m)
  instMod : ∀ m, letI := instAdd m; Module k (obj m)
  d : ∀ m,
    letI := instAdd (m + 1); letI := instMod (m + 1)
    letI := instAdd m; letI := instMod m
    obj (m + 1) →ₗ[k] obj m
  d_comp_d : ∀ m (x : obj (m + 2)), d m (d (m + 1) x) = 0

instance instAddObj {k : Type} [CommRing k] (C : NonNegChainComplex k) (m : Nat) :
    AddCommGroup (C.obj m) := C.instAdd m

instance instModObj {k : Type} [CommRing k] (C : NonNegChainComplex k) (m : Nat) :
    Module k (C.obj m) := C.instMod m

def castObj {k : Type} [CommRing k] (C : NonNegChainComplex k) {a b : Nat} (h : a = b) :
    C.obj a ≃ₗ[k] C.obj b := by
  subst h
  exact LinearEquiv.refl k (C.obj a)

def EndMap {k : Type} [CommRing k] (C : NonNegChainComplex k) (r : Nat) : Type :=
  ∀ m : Nat,
    C.obj m →ₗ[k] C.obj (m + r)

def zeroEnd {k : Type} [CommRing k] (C : NonNegChainComplex k) (r : Nat) : EndMap C r :=
  fun _ =>
    0

def addEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f g : EndMap C r) : EndMap C r :=
  fun m =>
    f m + g m

def negEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f : EndMap C r) : EndMap C r :=
  fun m =>
    Neg.neg (f m)

def subEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f g : EndMap C r) : EndMap C r :=
  addEnd f (negEnd g)

def zsmulEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (c : Int) (f : EndMap C r) : EndMap C r :=
  fun m =>
    c • f m

def signPow (n : Nat) : Int :=
  if n % 2 = 0 then 1 else -1

def sumFinEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat} :
    ∀ n : Nat, (Fin n → EndMap C r) → EndMap C r
  | 0, _ => zeroEnd C r
  | n + 1, f => addEnd (f 0) (sumFinEnd n (fun i => f i.succ))

def idEnd {k : Type} [CommRing k] (C : NonNegChainComplex k) : EndMap C 0 :=
  fun _ =>
    LinearMap.id

def castEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r₁ r₂ : Nat}
    (h : r₁ = r₂) (f : EndMap C r₁) : EndMap C r₂ := by
  subst h
  exact f

def compEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r s : Nat}
    (f : EndMap C r) (g : EndMap C s) : EndMap C (r + s) :=
  fun m =>
    (castObj C (by omega : (m + s) + r = m + (r + s))).toLinearMap.comp ((f (m + s)).comp (g m))

def IsChainMap {k : Type} [CommRing k] {C : NonNegChainComplex k} (f : EndMap C 0) : Prop :=
  ∀ m (x : C.obj (m + 1)), C.d m (f (m + 1) x) = f m (C.d m x)

def diffEnd {k : Type} [CommRing k] {C : NonNegChainComplex k} {r : Nat}
    (f : EndMap C (r + 1)) : EndMap C r :=
  fun m =>
    match m with
    | 0 =>
      (castObj C (Nat.zero_add r).symm).toLinearMap.comp
        ((C.d r).comp
          ((castObj C (Nat.zero_add (r + 1))).toLinearMap.comp (f 0)))
    | m + 1 =>
      (C.d ((m + 1) + r)).comp (f (m + 1)) -
        signPow (r + 1) •
          ((castObj C (by omega : m + (r + 1) = (m + 1) + r)).toLinearMap.comp
            ((f m).comp (C.d m)))

def mergeTuple {G : Type} [Group G] {n : Nat} (i : Fin (n + 1))
    (g : Fin (n + 2) → G) : Fin (n + 1) → G :=
  fun j =>
    if hlt : j.1 < i.1 then
      g ⟨j.1, by omega⟩
    else if heq : j.1 = i.1 then
      g ⟨i.1, by omega⟩ * g ⟨i.1 + 1, by omega⟩
    else
      g ⟨j.1 + 1, by omega⟩

def leftTuple {G : Type} {n : Nat} (i : Fin (n + 1))
    (g : Fin (n + 2) → G) : Fin (i.1 + 1) → G :=
  fun j => g ⟨j.1, by omega⟩

def rightTuple {G : Type} {n : Nat} (i : Fin (n + 1))
    (g : Fin (n + 2) → G) : Fin (n - i.1 + 1) → G :=
  fun j => g ⟨i.1 + 1 + j.1, by omega⟩

structure HomotopyCoherentAction (k G : Type) [CommRing k] [Group G]
    (C : NonNegChainComplex k) where
  act : ∀ n : Nat, (Fin (n + 1) → G) → EndMap C n
  act_zero_chainMap : ∀ g : Fin 1 → G, IsChainMap (act 0 g)
  act_diff : ∀ (n : Nat) (g : Fin (n + 2) → G),
    diffEnd (act (n + 1) g) =
      sumFinEnd (n + 1) (fun i =>
        zsmulEnd (signPow i.1)
          (subEnd
            (act n (mergeTuple i g))
            (castEnd (by omega : i.1 + (n - i.1) = n)
              (compEnd (act i.1 (leftTuple i g)) (act (n - i.1) (rightTuple i g))))))

def IsNormalizedHCA {k G : Type} [CommRing k] [Group G] {C : NonNegChainComplex k}
    (h : HomotopyCoherentAction k G C) : Prop :=
  h.act 0 (fun _ => 1) = idEnd C ∧
  ∀ (n : Nat) (g : Fin (n + 2) → G), (∃ j, g j = 1) → h.act (n + 1) g = zeroEnd C (n + 1)

def TensorObj {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k) (m : Nat) : Type :=
  ∀ i : Fin (m + 1),
    C₁.obj i.1 ⊗[k] C₂.obj (m - i.1)

instance tensorAdd {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k) (m : Nat) :
    AddCommGroup (TensorObj C₁ C₂ m) :=
  @Pi.addCommGroup (Fin (m + 1)) _ (fun _ =>
    inferInstance)

instance tensorMod {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k) (m : Nat) :
    Module k (TensorObj C₁ C₂ m) :=
  letI : ∀ i : Fin (m + 1),
      AddCommGroup (
        C₁.obj i.1 ⊗[k] C₂.obj (m - i.1)) := fun _ =>
    inferInstance
  letI : ∀ i : Fin (m + 1),
      Module k (
        C₁.obj i.1 ⊗[k] C₂.obj (m - i.1)) := fun _ =>
    inferInstance
  Pi.module _ _ k

def tensorDiff {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k) (m : Nat) :
    TensorObj C₁ C₂ (m + 1) →ₗ[k] TensorObj C₁ C₂ m :=
  {
    toFun := fun x i =>
      let d1 : C₁.obj (i.1 + 1) ⊗[k] C₂.obj (m + 1 - (i.1 + 1)) →ₗ[k]
          C₁.obj i.1 ⊗[k] C₂.obj (m - i.1) :=
        TensorProduct.map (C₁.d i.1) (castObj C₂ (by omega : m + 1 - (i.1 + 1) = m - i.1)).toLinearMap
      let d2 : C₁.obj i.1 ⊗[k] C₂.obj (m + 1 - i.1) →ₗ[k]
          C₁.obj i.1 ⊗[k] C₂.obj (m - i.1) :=
        TensorProduct.map LinearMap.id
          ((C₂.d (m - i.1)).comp (castObj C₂ (by omega : m + 1 - i.1 = m - i.1 + 1)).toLinearMap)
      d1 (x i.succ) + signPow i.1 • d2 (x i.castSucc)
    map_add' := fun x y => by
      funext i
      let d1 : C₁.obj (i.1 + 1) ⊗[k] C₂.obj (m + 1 - (i.1 + 1)) →ₗ[k]
          C₁.obj i.1 ⊗[k] C₂.obj (m - i.1) :=
        TensorProduct.map (C₁.d i.1) (castObj C₂ (by omega : m + 1 - (i.1 + 1) = m - i.1)).toLinearMap
      let d2 : C₁.obj i.1 ⊗[k] C₂.obj (m + 1 - i.1) →ₗ[k]
          C₁.obj i.1 ⊗[k] C₂.obj (m - i.1) :=
        TensorProduct.map LinearMap.id
          ((C₂.d (m - i.1)).comp (castObj C₂ (by omega : m + 1 - i.1 = m - i.1 + 1)).toLinearMap)
      change d1 (x i.succ + y i.succ) + signPow i.1 • d2 (x i.castSucc + y i.castSucc) =
        (d1 (x i.succ) + signPow i.1 • d2 (x i.castSucc)) +
        (d1 (y i.succ) + signPow i.1 • d2 (y i.castSucc))
      simp only [map_add, smul_add]
      abel
    map_smul' := fun r x => by
      funext i
      let d1 : C₁.obj (i.1 + 1) ⊗[k] C₂.obj (m + 1 - (i.1 + 1)) →ₗ[k]
          C₁.obj i.1 ⊗[k] C₂.obj (m - i.1) :=
        TensorProduct.map (C₁.d i.1) (castObj C₂ (by omega : m + 1 - (i.1 + 1) = m - i.1)).toLinearMap
      let d2 : C₁.obj i.1 ⊗[k] C₂.obj (m + 1 - i.1) →ₗ[k]
          C₁.obj i.1 ⊗[k] C₂.obj (m - i.1) :=
        TensorProduct.map LinearMap.id
          ((C₂.d (m - i.1)).comp (castObj C₂ (by omega : m + 1 - i.1 = m - i.1 + 1)).toLinearMap)
      change d1 (r • x i.succ) + signPow i.1 • d2 (r • x i.castSucc) =
        r • (d1 (x i.succ) + signPow i.1 • d2 (x i.castSucc))
      simp only [map_smul, smul_add, smul_comm r (signPow i.1)]
  }

def tensorComplex {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k) :
    NonNegChainComplex k where
  obj := TensorObj C₁ C₂
  instAdd := tensorAdd C₁ C₂
  instMod := tensorMod C₁ C₂
  d := tensorDiff C₁ C₂
  d_comp_d m x := by
    have tensorDiff_apply : ∀ (n : Nat) (y : TensorObj C₁ C₂ (n + 1)) (j : Fin (n + 1)),
        tensorDiff C₁ C₂ n y j =
          TensorProduct.map (C₁.d j.1) (castObj C₂ (by omega : n + 1 - (j.1 + 1) = n - j.1)).toLinearMap (y j.succ) +
          signPow j.1 • TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
            ((C₂.d (n - j.1)).comp (castObj C₂ (by omega : n + 1 - j.1 = n - j.1 + 1)).toLinearMap) (y j.castSucc) :=
      fun _ _ _ => rfl
    have d_castObj_d : ∀ (C : NonNegChainComplex k) {a b c : Nat}
        (h1 : b = a + 1) (h2 : c = b + 1) (v : C.obj c),
        C.d a (castObj C h1 (C.d b (castObj C h2 v))) = 0 := by
      intro C a b c h1 h2 v; subst h1; subst h2; exact C.d_comp_d a v
    have castObj_d_castObj : ∀ (C : NonNegChainComplex k) {a b c d : Nat}
        (h1 : b = a) (h2 : c = b + 1) (h3 : c = d) (h4 : d = a + 1) (v : C.obj c),
        castObj C h1 (C.d b (castObj C h2 v)) = C.d a (castObj C h4 (castObj C h3 v)) := by
      intro C a b c d h1 h2 h3 h4 v; subst h1; subst h3; subst h4; rfl
    funext i
    change tensorDiff C₁ C₂ m (tensorDiff C₁ C₂ (m + 1) x) i = 0
    rw [tensorDiff_apply, tensorDiff_apply, tensorDiff_apply]
    simp only [map_add, map_zsmul]
    have h1 : ∀ z : C₁.obj (i.1 + 2) ⊗[k] C₂.obj (m + 2 - (i.1 + 2)),
        TensorProduct.map (C₁.d i.1) (castObj C₂ (by omega : m + 1 - (i.1 + 1) = m - i.1)).toLinearMap
          (TensorProduct.map (C₁.d (i.1 + 1))
            (castObj C₂ (by omega : m + 2 - (i.1 + 2) = m + 1 - (i.1 + 1))).toLinearMap z) = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.map_tmul, C₁.d_comp_d, TensorProduct.zero_tmul]
      | add a b ha hb => simp [map_add, ha, hb]
    have h2 : ∀ z : C₁.obj i.1 ⊗[k] C₂.obj (m + 2 - i.1),
        TensorProduct.map (LinearMap.id : C₁.obj i.1 →ₗ[k] C₁.obj i.1)
          ((C₂.d (m - i.1)).comp (castObj C₂ (by omega : m + 1 - i.1 = m - i.1 + 1)).toLinearMap)
          (TensorProduct.map (LinearMap.id : C₁.obj i.1 →ₗ[k] C₁.obj i.1)
            ((C₂.d (m + 1 - i.1)).comp (castObj C₂ (by omega : m + 2 - i.1 = m + 1 - i.1 + 1)).toLinearMap) z) = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [d_castObj_d C₂ (by omega : m + 1 - i.1 = m - i.1 + 1) (by omega : m + 2 - i.1 = m + 1 - i.1 + 1) v,
          TensorProduct.tmul_zero]
      | add a b ha hb => simp [map_add, ha, hb]
    have hcross : ∀ z : C₁.obj (i.1 + 1) ⊗[k] C₂.obj (m + 2 - (i.1 + 1)),
        TensorProduct.map (C₁.d i.1) (castObj C₂ (by omega : m + 1 - (i.1 + 1) = m - i.1)).toLinearMap
          (TensorProduct.map (LinearMap.id : C₁.obj (i.1 + 1) →ₗ[k] C₁.obj (i.1 + 1))
            ((C₂.d (m + 1 - (i.1 + 1))).comp
              (castObj C₂ (by omega : m + 2 - (i.1 + 1) = m + 1 - (i.1 + 1) + 1)).toLinearMap) z) =
        TensorProduct.map (LinearMap.id : C₁.obj i.1 →ₗ[k] C₁.obj i.1)
          ((C₂.d (m - i.1)).comp (castObj C₂ (by omega : m + 1 - i.1 = m - i.1 + 1)).toLinearMap)
          (TensorProduct.map (C₁.d i.1)
            (castObj C₂ (by omega : m + 2 - (i.1 + 1) = m + 1 - i.1)).toLinearMap z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
        exact congrArg (fun w => C₁.d i.1 u ⊗ₜ[k] w)
          (castObj_d_castObj C₂ (by omega : m + 1 - (i.1 + 1) = m - i.1)
            (by omega : m + 2 - (i.1 + 1) = m + 1 - (i.1 + 1) + 1)
            (by omega : m + 2 - (i.1 + 1) = m + 1 - i.1)
            (by omega : m + 1 - i.1 = m - i.1 + 1) v)
      | add a b ha hb => simp [map_add, ha, hb]
    have hs : signPow (i.1 + 1) = -signPow i.1 := by
      unfold signPow; omega
    have h1' : TensorProduct.map (C₁.d i.1) (castObj C₂ (by omega : m + 1 - (i.1 + 1) = m - i.1)).toLinearMap
        (TensorProduct.map (C₁.d i.succ.1)
          (castObj C₂ (by omega : m + 2 - (i.succ.1 + 1) = m + 1 - i.succ.1)).toLinearMap (x i.succ.succ)) = 0 :=
      h1 (x i.succ.succ)
    have h2' : TensorProduct.map (LinearMap.id : C₁.obj i.1 →ₗ[k] C₁.obj i.1)
        ((C₂.d (m - i.1)).comp (castObj C₂ (by omega : m + 1 - i.1 = m - i.1 + 1)).toLinearMap)
        (TensorProduct.map (LinearMap.id : C₁.obj i.castSucc.1 →ₗ[k] C₁.obj i.castSucc.1)
          ((C₂.d (m + 1 - i.castSucc.1)).comp
            (castObj C₂ (by omega : m + 2 - i.castSucc.1 = m + 1 - i.castSucc.1 + 1)).toLinearMap)
          (x i.castSucc.castSucc)) = 0 :=
      h2 (x i.castSucc.castSucc)
    have hcross' : TensorProduct.map (C₁.d i.1) (castObj C₂ (by omega : m + 1 - (i.1 + 1) = m - i.1)).toLinearMap
        (TensorProduct.map (LinearMap.id : C₁.obj i.succ.1 →ₗ[k] C₁.obj i.succ.1)
          ((C₂.d (m + 1 - i.succ.1)).comp
            (castObj C₂ (by omega : m + 2 - i.succ.1 = m + 1 - i.succ.1 + 1)).toLinearMap)
          (x i.succ.castSucc)) =
      TensorProduct.map (LinearMap.id : C₁.obj i.1 →ₗ[k] C₁.obj i.1)
        ((C₂.d (m - i.1)).comp (castObj C₂ (by omega : m + 1 - i.1 = m - i.1 + 1)).toLinearMap)
        (TensorProduct.map (C₁.d i.castSucc.1)
          (castObj C₂ (by omega : m + 2 - (i.castSucc.1 + 1) = m + 1 - i.castSucc.1)).toLinearMap
          (x i.castSucc.succ)) :=
      hcross (x i.castSucc.succ)
    rw [h1', h2', zero_add, smul_zero, add_zero, hcross', Fin.val_succ, hs, neg_smul, neg_add_cancel]

def tensorEndMap {k : Type} [CommRing k] {C₁ C₂ : NonNegChainComplex k} {r s : Nat}
    (f : EndMap C₁ r) (g : EndMap C₂ s) : EndMap (tensorComplex C₁ C₂) (r + s) :=
  fun m =>
    {
      toFun := fun x j =>
        if h : r ≤ j.1 ∧ j.1 ≤ m + r then
          let i : Fin (m + 1) := ⟨j.1 - r, by omega⟩
          let map1 : C₁.obj i.1 →ₗ[k] C₁.obj j.1 :=
            (castObj C₁ (by dsimp [i]; omega : i.1 + r = j.1)).toLinearMap.comp (f i.1)
          let map2 : C₂.obj (m - i.1) →ₗ[k] C₂.obj (m + (r + s) - j.1) :=
            (castObj C₂ (by dsimp [i]; omega : m - i.1 + s = m + (r + s) - j.1)).toLinearMap.comp (g (m - i.1))
          signPow (s * i.1) • TensorProduct.map map1 map2 (x i)
        else
          0
      map_add' := fun x y => by
        funext j
        by_cases h : r ≤ j.1 ∧ j.1 ≤ m + r
        · let i : Fin (m + 1) := ⟨j.1 - r, by omega⟩
          let map1 : C₁.obj i.1 →ₗ[k] C₁.obj j.1 :=
            (castObj C₁ (by dsimp [i]; omega : i.1 + r = j.1)).toLinearMap.comp (f i.1)
          let map2 : C₂.obj (m - i.1) →ₗ[k] C₂.obj (m + (r + s) - j.1) :=
            (castObj C₂ (by dsimp [i]; omega : m - i.1 + s = m + (r + s) - j.1)).toLinearMap.comp (g (m - i.1))
          change (if h' : r ≤ j.1 ∧ j.1 ≤ m + r then
              signPow (s * i.1) • TensorProduct.map map1 map2 (x i + y i) else 0) =
            (if h' : r ≤ j.1 ∧ j.1 ≤ m + r then
              signPow (s * i.1) • TensorProduct.map map1 map2 (x i) else 0) +
            (if h' : r ≤ j.1 ∧ j.1 ≤ m + r then
              signPow (s * i.1) • TensorProduct.map map1 map2 (y i) else 0)
          simp only [dif_pos h, map_add, smul_add]
        · change (if h' : r ≤ j.1 ∧ j.1 ≤ m + r then
              let i : Fin (m + 1) := ⟨j.1 - r, by omega⟩
              signPow (s * i.1) • TensorProduct.map
                ((castObj C₁ (by dsimp [i]; omega : i.1 + r = j.1)).toLinearMap.comp (f i.1))
                ((castObj C₂ (by dsimp [i]; omega : m - i.1 + s = m + (r + s) - j.1)).toLinearMap.comp (g (m - i.1)))
                ((x + y) i) else 0) =
            (if h' : r ≤ j.1 ∧ j.1 ≤ m + r then
              let i : Fin (m + 1) := ⟨j.1 - r, by omega⟩
              signPow (s * i.1) • TensorProduct.map
                ((castObj C₁ (by dsimp [i]; omega : i.1 + r = j.1)).toLinearMap.comp (f i.1))
                ((castObj C₂ (by dsimp [i]; omega : m - i.1 + s = m + (r + s) - j.1)).toLinearMap.comp (g (m - i.1)))
                (x i) else 0) +
            (if h' : r ≤ j.1 ∧ j.1 ≤ m + r then
              let i : Fin (m + 1) := ⟨j.1 - r, by omega⟩
              signPow (s * i.1) • TensorProduct.map
                ((castObj C₁ (by dsimp [i]; omega : i.1 + r = j.1)).toLinearMap.comp (f i.1))
                ((castObj C₂ (by dsimp [i]; omega : m - i.1 + s = m + (r + s) - j.1)).toLinearMap.comp (g (m - i.1)))
                (y i) else 0)
          simp only [dif_neg h, add_zero]
      map_smul' := fun c x => by
        funext j
        by_cases h : r ≤ j.1 ∧ j.1 ≤ m + r
        · let i : Fin (m + 1) := ⟨j.1 - r, by omega⟩
          let map1 : C₁.obj i.1 →ₗ[k] C₁.obj j.1 :=
            (castObj C₁ (by dsimp [i]; omega : i.1 + r = j.1)).toLinearMap.comp (f i.1)
          let map2 : C₂.obj (m - i.1) →ₗ[k] C₂.obj (m + (r + s) - j.1) :=
            (castObj C₂ (by dsimp [i]; omega : m - i.1 + s = m + (r + s) - j.1)).toLinearMap.comp (g (m - i.1))
          change (if h' : r ≤ j.1 ∧ j.1 ≤ m + r then
              signPow (s * i.1) • TensorProduct.map map1 map2 (c • x i) else 0) =
            c • (if h' : r ≤ j.1 ∧ j.1 ≤ m + r then
              signPow (s * i.1) • TensorProduct.map map1 map2 (x i) else 0)
          simp only [dif_pos h, map_smul, smul_comm c (signPow (s * i.1))]
        · change (if h' : r ≤ j.1 ∧ j.1 ≤ m + r then
              let i : Fin (m + 1) := ⟨j.1 - r, by omega⟩
              signPow (s * i.1) • TensorProduct.map
                ((castObj C₁ (by dsimp [i]; omega : i.1 + r = j.1)).toLinearMap.comp (f i.1))
                ((castObj C₂ (by dsimp [i]; omega : m - i.1 + s = m + (r + s) - j.1)).toLinearMap.comp (g (m - i.1)))
                ((c • x) i) else 0) =
            c • (if h' : r ≤ j.1 ∧ j.1 ≤ m + r then
              let i : Fin (m + 1) := ⟨j.1 - r, by omega⟩
              signPow (s * i.1) • TensorProduct.map
                ((castObj C₁ (by dsimp [i]; omega : i.1 + r = j.1)).toLinearMap.comp (f i.1))
                ((castObj C₂ (by dsimp [i]; omega : m - i.1 + s = m + (r + s) - j.1)).toLinearMap.comp (g (m - i.1)))
                (x i) else 0)
          simp only [dif_neg h, smul_zero]
    }

def CycleSub {k : Type} [CommRing k] (C : NonNegChainComplex k) (m : Nat) :
    Submodule k (C.obj m) :=
  match m with
  | 0 => ⊤
  | n + 1 =>
    LinearMap.ker (C.d n)

def BoundarySub {k : Type} [CommRing k] (C : NonNegChainComplex k) (m : Nat) :
    Submodule k (CycleSub C m) :=
  LinearMap.range
    ({
      toFun := fun x =>
        ⟨C.d m x, by
          cases m with
          | zero => trivial
          | succ n => dsimp only [CycleSub]; exact LinearMap.mem_ker.mpr (C.d_comp_d n x)⟩
      map_add' := fun x y => Subtype.ext ((C.d m).map_add x y)
      map_smul' := fun r x => Subtype.ext ((C.d m).map_smul r x)
    } : C.obj (m + 1) →ₗ[k] CycleSub C m)

def Homology {k : Type} [CommRing k] (C : NonNegChainComplex k) (m : Nat) : Type :=
  CycleSub C m ⧸ BoundarySub C m

instance homologyAdd {k : Type} [CommRing k] (C : NonNegChainComplex k) (m : Nat) :
    AddCommGroup (Homology C m) :=
  inferInstanceAs (AddCommGroup (CycleSub C m ⧸ BoundarySub C m))

instance homologyMod {k : Type} [CommRing k] (C : NonNegChainComplex k) (m : Nat) :
    Module k (Homology C m) :=
  inferInstanceAs (Module k (CycleSub C m ⧸ BoundarySub C m))

def inducedHomology {k : Type} [CommRing k] {C : NonNegChainComplex k}
    (f : EndMap C 0) (hf : IsChainMap f) (m : Nat) :
    Homology C m →ₗ[k] Homology C m :=
  Submodule.mapQ (BoundarySub C m) (BoundarySub C m)
    ({
      toFun := fun x =>
        ⟨f m x.1, by
          cases m with
          | zero => trivial
          | succ n =>
            dsimp only [CycleSub]
            rw [LinearMap.mem_ker, hf n x.1]
            have hx : C.d n x.1 = 0 := x.2
            rw [hx, map_zero]⟩
      map_add' := fun x y => Subtype.ext ((f m).map_add x.1 y.1)
      map_smul' := fun r x => Subtype.ext ((f m).map_smul r x.1)
    } : CycleSub C m →ₗ[k] CycleSub C m)
    (by
      rintro _ ⟨y, rfl⟩
      exact ⟨f (m + 1) y, Subtype.ext (hf m y)⟩)

def tensorEmbed {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k) (p q : Nat) :
    C₁.obj p ⊗[k] C₂.obj q →ₗ[k] TensorObj C₁ C₂ (p + q) :=
  {
    toFun := fun z j =>
      if h : j.1 = p then
        TensorProduct.map
          (castObj C₁ h.symm).toLinearMap
          (castObj C₂ (by omega : q = p + q - j.1)).toLinearMap z
      else
        0
    map_add' := fun x y => by
      funext j
      show (if h : j.1 = p then TensorProduct.map (castObj C₁ h.symm).toLinearMap
          (castObj C₂ (by omega : q = p + q - j.1)).toLinearMap (x + y) else 0) =
        (if h : j.1 = p then TensorProduct.map (castObj C₁ h.symm).toLinearMap
          (castObj C₂ (by omega : q = p + q - j.1)).toLinearMap x else 0) +
        (if h : j.1 = p then TensorProduct.map (castObj C₁ h.symm).toLinearMap
          (castObj C₂ (by omega : q = p + q - j.1)).toLinearMap y else 0)
      split_ifs with h
      · exact map_add _ x y
      · simp
    map_smul' := fun r x => by
      funext j
      change (if h : j.1 = p then TensorProduct.map (castObj C₁ h.symm).toLinearMap
          (castObj C₂ (by omega : q = p + q - j.1)).toLinearMap (r • x) else 0) =
        r • (if h : j.1 = p then TensorProduct.map (castObj C₁ h.symm).toLinearMap
          (castObj C₂ (by omega : q = p + q - j.1)).toLinearMap x else 0)
      split_ifs with h
      · exact map_smul _ r x
      · simp
  }

def kunnethCycleBil {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k) (p q : Nat) :
    CycleSub C₁ p →ₗ[k] CycleSub C₂ q →ₗ[k] Homology (tensorComplex C₁ C₂) (p + q) :=
  LinearMap.mk₂ k
    (fun x y =>
      Submodule.Quotient.mk
        ⟨tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ[k] y.1), by
          have hmem : ∀ (n : Nat) (hm : p + q = n + 1),
              tensorDiff C₁ C₂ n (castObj (tensorComplex C₁ C₂) hm (tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ[k] y.1))) = 0 := by
            have tensorDiff_apply : ∀ (n : Nat) (z : TensorObj C₁ C₂ (n + 1)) (j : Fin (n + 1)),
                tensorDiff C₁ C₂ n z j =
                  TensorProduct.map (C₁.d j.1) (castObj C₂ (by omega : n + 1 - (j.1 + 1) = n - j.1)).toLinearMap (z j.succ) +
                  signPow j.1 • TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
                    ((C₂.d (n - j.1)).comp (castObj C₂ (by omega : n + 1 - j.1 = n - j.1 + 1)).toLinearMap) (z j.castSucc) :=
              fun _ _ _ => rfl
            have castTensorEmbed : ∀ (m : Nat) (hm : p + q = m) (j : Fin (m + 1)),
                castObj (tensorComplex C₁ C₂) hm (tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ[k] y.1)) j =
                  if hj : j.1 = p then
                    TensorProduct.map (castObj C₁ hj.symm).toLinearMap
                      (castObj C₂ (by omega : q = m - j.1)).toLinearMap (x.1 ⊗ₜ[k] y.1)
                  else 0 := by
              intro m hm j; subst hm; rfl
            have d_castObj_cycle : ∀ (C : NonNegChainComplex k) {a b : Nat}
                (h : b = a + 1) (c : CycleSub C b), C.d a (castObj C h c.1) = 0 := by
              intro C a b h c; subst h; exact c.2
            have d_castObj2_cycle : ∀ (C : NonNegChainComplex k) {a b c : Nat}
                (h1 : b = c) (h2 : c = a + 1) (v : CycleSub C b),
                C.d a (castObj C h2 (castObj C h1 v.1)) = 0 := by
              intro C a b c h1 h2 v; subst h1; subst h2; exact v.2
            intro n hm
            funext i
            erw [tensorDiff_apply]
            rw [castTensorEmbed (n + 1) hm i.succ, castTensorEmbed (n + 1) hm i.castSucc]
            have ht1 : TensorProduct.map (C₁.d i.1)
                (castObj C₂ (by omega : n + 1 - (i.1 + 1) = n - i.1)).toLinearMap
                (if hj : i.succ.1 = p then
                  TensorProduct.map (castObj C₁ hj.symm).toLinearMap
                    (castObj C₂ (by omega : q = n + 1 - i.succ.1)).toLinearMap (x.1 ⊗ₜ[k] y.1)
                else 0) = 0 := by
              split_ifs with hj
              · simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe]
                rw [d_castObj_cycle C₁ hj.symm x, TensorProduct.zero_tmul]
              · simp
            have ht2 : TensorProduct.map (LinearMap.id : C₁.obj i.1 →ₗ[k] C₁.obj i.1)
                ((C₂.d (n - i.1)).comp
                  (castObj C₂ (by omega : n + 1 - i.1 = n - i.1 + 1)).toLinearMap)
                (if hj : i.castSucc.1 = p then
                  TensorProduct.map (castObj C₁ hj.symm).toLinearMap
                    (castObj C₂ (by omega : q = n + 1 - i.castSucc.1)).toLinearMap (x.1 ⊗ₜ[k] y.1)
                else 0) = 0 := by
              split_ifs with hj
              · simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
                rw [d_castObj2_cycle C₂ (by omega : q = n + 1 - i.castSucc.1)
                  (by simp only [Fin.val_castSucc]; omega : n + 1 - i.castSucc.1 = n - i.1 + 1) y, TensorProduct.tmul_zero]
              · simp
            rw [ht1, ht2, smul_zero, add_zero]
            rfl
          have hfin : ∀ (m : Nat) (hm : p + q = m),
              castObj (tensorComplex C₁ C₂) hm (tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ[k] y.1)) ∈
                CycleSub (tensorComplex C₁ C₂) m := by
            intro m hm
            cases m with
            | zero => trivial
            | succ n => dsimp only [CycleSub]; exact LinearMap.mem_ker.mpr (hmem n hm)
          exact hfin (p + q) rfl⟩)
    (fun x₁ x₂ y => by
      erw [← Submodule.Quotient.mk_add]
      congr 1; apply Subtype.ext
      change tensorEmbed C₁ C₂ p q ((x₁.1 + x₂.1) ⊗ₜ[k] y.1) =
        tensorEmbed C₁ C₂ p q (x₁.1 ⊗ₜ[k] y.1) + tensorEmbed C₁ C₂ p q (x₂.1 ⊗ₜ[k] y.1)
      rw [TensorProduct.add_tmul, map_add])
    (fun r x y => by
      erw [← Submodule.Quotient.mk_smul]
      congr 1; apply Subtype.ext
      change tensorEmbed C₁ C₂ p q ((r • x.1) ⊗ₜ[k] y.1) =
        r • tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ[k] y.1)
      rw [← TensorProduct.smul_tmul', map_smul])
    (fun x y₁ y₂ => by
      erw [← Submodule.Quotient.mk_add]
      congr 1; apply Subtype.ext
      change tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ[k] (y₁.1 + y₂.1)) =
        tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ[k] y₁.1) + tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ[k] y₂.1)
      rw [TensorProduct.tmul_add, map_add])
    (fun r x y => by
      erw [← Submodule.Quotient.mk_smul]
      congr 1; apply Subtype.ext
      change tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ[k] (r • y.1)) =
        r • tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ[k] y.1)
      rw [TensorProduct.tmul_smul, map_smul])

def kunnethMap {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k) (p q : Nat) :
    Homology C₁ p ⊗[k] Homology C₂ q →ₗ[k] Homology (tensorComplex C₁ C₂) (p + q) :=
  TensorProduct.lift
    (Submodule.liftQ (BoundarySub C₁ p)
      ({
        toFun := fun x =>
          Submodule.liftQ (BoundarySub C₂ q) (kunnethCycleBil C₁ C₂ p q x) (by
            rintro _ ⟨w, rfl⟩
            change Submodule.Quotient.mk _ = 0
            rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨@HSMul.hSMul _ _ _ (@instHSMul _ _ (tensorAdd C₁ C₂ (p + q + 1)).toSMul)
              (signPow p) (castObj (tensorComplex C₁ C₂) (by omega : p + (q + 1) = p + q + 1)
                (tensorEmbed C₁ C₂ p (q + 1) (x.1 ⊗ₜ[k] w))), Subtype.ext ?_⟩
            have tensorDiff_apply : ∀ (n : Nat) (z : TensorObj C₁ C₂ (n + 1)) (i : Fin (n + 1)),
                tensorDiff C₁ C₂ n z i =
                  TensorProduct.map (C₁.d i.1) (castObj C₂ (by omega : n + 1 - (i.1 + 1) = n - i.1)).toLinearMap (z i.succ) +
                  signPow i.1 • TensorProduct.map (LinearMap.id : C₁.obj i.1 →ₗ[k] C₁.obj i.1)
                    ((C₂.d (n - i.1)).comp (castObj C₂ (by omega : n + 1 - i.1 = n - i.1 + 1)).toLinearMap) (z i.castSucc) :=
              fun _ _ _ => rfl
            have d_castObj_cycle : ∀ (C : NonNegChainComplex k) {a b : Nat}
                (h : b = a + 1) (c : CycleSub C b), C.d a (castObj C h c.1) = 0 := by
              intro C a b h c; subst h; exact c.2
            have castObj_d_castObj : ∀ (C : NonNegChainComplex k) {a b c d : Nat}
                (h1 : b = a) (h2 : c = b + 1) (h3 : c = d) (h4 : d = a + 1) (v : C.obj c),
                castObj C h1 (C.d b (castObj C h2 v)) = C.d a (castObj C h4 (castObj C h3 v)) := by
              intro C a b c d h1 h2 h3 h4 v; subst h1; subst h3; subst h4; rfl
            have tensorEmbed_apply : ∀ (z : C₁.obj p ⊗[k] C₂.obj q) (i : Fin (p + q + 1)),
                tensorEmbed C₁ C₂ p q z i =
                  if h : i.1 = p then
                    TensorProduct.map (castObj C₁ h.symm).toLinearMap
                      (castObj C₂ (by omega : q = p + q - i.1)).toLinearMap z
                  else 0 :=
              fun _ _ => rfl
            funext j
            have htd : tensorDiff C₁ C₂ (p + q)
                (@HSMul.hSMul _ _ _ (@instHSMul _ _ (tensorAdd C₁ C₂ (p + q + 1)).toSMul)
                  (signPow p) (castObj (tensorComplex C₁ C₂) (by omega : p + (q + 1) = p + q + 1)
                    (tensorEmbed C₁ C₂ p (q + 1) (x.1 ⊗ₜ[k] w)))) =
                @HSMul.hSMul _ _ _ (@instHSMul _ _ (tensorAdd C₁ C₂ (p + q)).toSMul)
                  (signPow p) (tensorDiff C₁ C₂ (p + q)
                    (castObj (tensorComplex C₁ C₂) (by omega : p + (q + 1) = p + q + 1)
                      (tensorEmbed C₁ C₂ p (q + 1) (x.1 ⊗ₜ[k] w)))) :=
              map_zsmul (tensorDiff C₁ C₂ (p + q)) _ _
            change tensorDiff C₁ C₂ (p + q) _ j = tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ[k] C₂.d q w) j
            erw [htd]
            change signPow p • tensorDiff C₁ C₂ (p + q) _ j = _
            erw [tensorDiff_apply]
            have hcast : ∀ (l : Fin (p + q + 2)),
                castObj (tensorComplex C₁ C₂) (by omega : p + (q + 1) = p + q + 1)
                  (tensorEmbed C₁ C₂ p (q + 1) (x.1 ⊗ₜ[k] w)) l =
                if hl : l.1 = p then
                  TensorProduct.map
                    (castObj C₁ hl.symm).toLinearMap
                    (castObj C₂ (by omega : q + 1 = p + q + 1 - l.1)).toLinearMap (x.1 ⊗ₜ[k] w)
                else 0 := by
              intro l
              rfl
            rw [hcast j.succ, hcast j.castSucc]
            have ht1 : TensorProduct.map (C₁.d j.1)
                (castObj C₂ (by omega : p + q + 1 - (j.1 + 1) = p + q - j.1)).toLinearMap
                (if hl : j.succ.1 = p then
                  TensorProduct.map (castObj C₁ hl.symm).toLinearMap
                    (castObj C₂ (by omega : q + 1 = p + q + 1 - j.succ.1)).toLinearMap (x.1 ⊗ₜ[k] w)
                else 0) = 0 := by
              split_ifs with hl
              · simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe]
                rw [d_castObj_cycle C₁ hl.symm x, TensorProduct.zero_tmul]
              · simp
            rw [ht1, zero_add]
            erw [tensorEmbed_apply]
            simp only [Fin.val_castSucc]
            split_ifs with hj1
            · simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
              rw [← mul_smul]
              have hsq : signPow p * signPow j.1 = 1 := by
                rw [hj1]; unfold signPow; split_ifs <;> norm_num
              rw [hsq, one_smul]
              exact congrArg (fun z => castObj C₁ hj1.symm x.1 ⊗ₜ[k] z)
                (castObj_d_castObj C₂ (by omega : q = p + q - j.1)
                  rfl (by omega : q + 1 = p + q + 1 - j.1)
                  (by omega : p + q + 1 - j.1 = p + q - j.1 + 1) w).symm
            · simp)
        map_add' := fun x₁ x₂ => by
          apply Submodule.linearMap_qext
          ext y
          exact (kunnethCycleBil C₁ C₂ p q).map_add x₁ x₂ |> fun h => congrArg (fun f => f y) h
        map_smul' := fun r x => by
          apply Submodule.linearMap_qext
          ext y
          exact (kunnethCycleBil C₁ C₂ p q).map_smul r x |> fun h => congrArg (fun f => f y) h
      } : CycleSub C₁ p →ₗ[k] Homology C₂ q →ₗ[k] Homology (tensorComplex C₁ C₂) (p + q))
      (by
        rintro _ ⟨u, rfl⟩
        apply Submodule.linearMap_qext
        ext y
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨castObj (tensorComplex C₁ C₂) (by omega : (p + 1) + q = p + q + 1)
          (tensorEmbed C₁ C₂ (p + 1) q (u ⊗ₜ[k] y.1)), Subtype.ext ?_⟩
        have tensorDiff_apply : ∀ (n : Nat) (z : TensorObj C₁ C₂ (n + 1)) (i : Fin (n + 1)),
            tensorDiff C₁ C₂ n z i =
              TensorProduct.map (C₁.d i.1) (castObj C₂ (by omega : n + 1 - (i.1 + 1) = n - i.1)).toLinearMap (z i.succ) +
              signPow i.1 • TensorProduct.map (LinearMap.id : C₁.obj i.1 →ₗ[k] C₁.obj i.1)
                ((C₂.d (n - i.1)).comp (castObj C₂ (by omega : n + 1 - i.1 = n - i.1 + 1)).toLinearMap) (z i.castSucc) :=
          fun _ _ _ => rfl
        have castTensorEmbed : ∀ (m : Nat) (hm : (p + 1) + q = m) (i : Fin (m + 1)),
            castObj (tensorComplex C₁ C₂) hm (tensorEmbed C₁ C₂ (p + 1) q (u ⊗ₜ[k] y.1)) i =
              if hj : i.1 = p + 1 then
                TensorProduct.map (castObj C₁ hj.symm).toLinearMap
                  (castObj C₂ (by omega : q = m - i.1)).toLinearMap (u ⊗ₜ[k] y.1)
              else 0 := by
          intro m hm i; subst hm; rfl
        have d_castObj2_cycle : ∀ (C : NonNegChainComplex k) {a b c : Nat}
            (h1 : b = c) (h2 : c = a + 1) (v : CycleSub C b),
            C.d a (castObj C h2 (castObj C h1 v.1)) = 0 := by
          intro C a b c h1 h2 v; subst h1; subst h2; exact v.2
        have castObj_d_castObj : ∀ (C : NonNegChainComplex k) {a b c d : Nat}
            (h1 : b = a) (h2 : c = b + 1) (h3 : c = d) (h4 : d = a + 1) (v : C.obj c),
            castObj C h1 (C.d b (castObj C h2 v)) = C.d a (castObj C h4 (castObj C h3 v)) := by
          intro C a b c d h1 h2 h3 h4 v; subst h1; subst h3; subst h4; rfl
        have tensorEmbed_apply : ∀ (z : C₁.obj p ⊗[k] C₂.obj q) (i : Fin (p + q + 1)),
            tensorEmbed C₁ C₂ p q z i =
              if h : i.1 = p then
                TensorProduct.map (castObj C₁ h.symm).toLinearMap
                  (castObj C₂ (by omega : q = p + q - i.1)).toLinearMap z
              else 0 :=
          fun _ _ => rfl
        funext j
        change tensorDiff C₁ C₂ (p + q)
          (castObj (tensorComplex C₁ C₂) (by omega : (p + 1) + q = p + q + 1)
            (tensorEmbed C₁ C₂ (p + 1) q (u ⊗ₜ[k] y.1))) j =
          tensorEmbed C₁ C₂ p q (C₁.d p u ⊗ₜ[k] y.1) j
        erw [tensorDiff_apply]
        rw [castTensorEmbed (p + q + 1) (by omega : (p + 1) + q = p + q + 1) j.succ,
          castTensorEmbed (p + q + 1) (by omega : (p + 1) + q = p + q + 1) j.castSucc]
        have ht2 : TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
            ((C₂.d (p + q - j.1)).comp
              (castObj C₂ (by omega : p + q + 1 - j.1 = p + q - j.1 + 1)).toLinearMap)
            (if hl : j.castSucc.1 = p + 1 then
              TensorProduct.map (castObj C₁ hl.symm).toLinearMap
                (castObj C₂ (by omega : q = p + q + 1 - j.castSucc.1)).toLinearMap (u ⊗ₜ[k] y.1)
            else 0) = 0 := by
          split_ifs with hl
          · simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
            rw [d_castObj2_cycle C₂ (by omega : q = p + q + 1 - j.castSucc.1)
              (by simp only [Fin.val_castSucc]; omega : p + q + 1 - j.castSucc.1 = p + q - j.1 + 1) y, TensorProduct.tmul_zero]
          · simp
        rw [ht2, smul_zero, add_zero]
        erw [tensorEmbed_apply]
        split_ifs with hj1 hj2
        · simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe]
          have h1 : C₁.d j.1 (castObj C₁ hj1.symm u) = castObj C₁ hj2.symm (C₁.d p u) :=
            (castObj_d_castObj C₁ hj2.symm rfl hj1.symm rfl u).symm
          have h2 : castObj C₂ (by omega : p + q + 1 - (j.1 + 1) = p + q - j.1)
              (castObj C₂ (by omega : q = p + q + 1 - j.succ.1) y.1) =
              castObj C₂ (by omega : q = p + q - j.1) y.1 := by
            have ha : ∀ (a b c : Nat) (h1 : a = b) (h2 : b = c) (v : C₂.obj a),
                castObj C₂ h2 (castObj C₂ h1 v) = castObj C₂ (h1.trans h2) v := by
              intro a b c h1 h2 v; subst h1; subst h2; rfl
            exact ha q (p + q + 1 - j.succ.1) (p + q - j.1) _ _ y.1
          rw [h1, h2]
        · exact absurd (by simp at hj1; omega) hj2
        · exact absurd (by simp; omega) hj1
        · simp))

theorem main :
    ∀ (k G : Type) [CommRing k] [Group G]
      (C₁ C₂ : NonNegChainComplex k)
      (h₁ : HomotopyCoherentAction k G C₁)
      (h₂ : HomotopyCoherentAction k G C₂),
    ∃ H : HomotopyCoherentAction k G (tensorComplex C₁ C₂),
      (∀ g : Fin 1 → G,
        H.act 0 g = tensorEndMap (h₁.act 0 g) (h₂.act 0 g)) ∧
      (∀ g : Fin 2 → G,
        H.act 1 g =
          addEnd
            (castEnd (by omega : 1 + (0 + 0) = 1)
              (tensorEndMap (h₁.act 1 g)
                (compEnd (h₂.act 0 (leftTuple 0 g)) (h₂.act 0 (rightTuple 0 g)))))
            (castEnd (by omega : 0 + 1 = 1)
              (tensorEndMap (h₁.act 0 (mergeTuple 0 g)) (h₂.act 1 g)))) ∧
      (IsNormalizedHCA h₁ → IsNormalizedHCA h₂ → IsNormalizedHCA H) ∧
      (∀ (g : G) (p q : Nat),
        (inducedHomology (H.act 0 (fun _ => g)) (H.act_zero_chainMap _) (p + q)).comp
          (kunnethMap C₁ C₂ p q) =
        (kunnethMap C₁ C₂ p q).comp
          (TensorProduct.map
            (inducedHomology (h₁.act 0 (fun _ => g)) (h₁.act_zero_chainMap _) p)
            (inducedHomology (h₂.act 0 (fun _ => g)) (h₂.act_zero_chainMap _) q))) ∧
      (∀ (g₁ g₂ : G) (m : Nat),
        inducedHomology (H.act 0 (fun _ => g₁ * g₂)) (H.act_zero_chainMap _) m =
          (inducedHomology (H.act 0 (fun _ => g₁)) (H.act_zero_chainMap _) m).comp
            (inducedHomology (H.act 0 (fun _ => g₂)) (H.act_zero_chainMap _) m)) := by
  sorry

end OMA.S_mo_390211
