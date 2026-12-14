import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.Module

/-!
# G-equivariant derived functors and exactness of G-invariants

Formalization of MathOverflow 155161:
When G is a finite group and char(k) does not divide |G| (i.e. (|G| : k) ≠ 0):
1. The Reynolds operator R_M(x) = |G|⁻¹ ∑_{g ∈ G} g • x is a natural k-linear G-invariant
   projection onto M^G; the G-invariants functor (-)^G is exact on G-modules over k (preserving
   exact sequences and surjections); and H^1(G, M) = 0 (every 1-cocycle is a 1-coboundary).
2. For every cochain complex C^• of G-modules over k and every degree n ∈ ℤ, the canonical
   comparison map H^{n+1}((C^•)^G) → (H^{n+1}(C^•))^G is a k-linear isomorphism.
3. Consequently, every G-equivariant quasi-isomorphism f : C^• → D^• restricts to a
   quasi-isomorphism f^G : (C^•)^G → (D^•)^G on G-invariant subcomplexes (explaining why
   G-equivariant derived functors are computed by taking G-invariants of ordinary ones).
4. Sharpness: for every integer p ≥ 2 and every field k with (p : k) = 0, the cyclic group
   of order p acting on the augmentation complex 0 → k^p → k → 0 satisfies (H^1(C^•))^G = 0
   while H^1((C^•)^G) ≠ 0, so (-)^G fails to commute with cohomology when char(k) ∣ |G|.
-/

namespace OMA.S_mo_155161

/-- A k-vector space equipped with a k-linear left action of a group G. -/
structure GModule (k G : Type) [Field k] [Group G] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  act : G → (carrier →ₗ[k] carrier)
  act_one : ∀ x : carrier, act 1 x = x
  act_mul : ∀ g₁ g₂ : G, ∀ x : carrier, act (g₁ * g₂) x = act g₁ (act g₂ x)

instance {k G : Type} [Field k] [Group G] (M : GModule k G) : AddCommGroup M.carrier :=
  M.addCommGroup

instance {k G : Type} [Field k] [Group G] (M : GModule k G) : Module k M.carrier :=
  M.module

/-- A G-equivariant k-linear map between G-modules. -/
structure GLinearMap {k G : Type} [Field k] [Group G] (M N : GModule k G) where
  toLinearMap : M.carrier →ₗ[k] N.carrier
  map_act : ∀ (g : G) (x : M.carrier), toLinearMap (M.act g x) = N.act g (toLinearMap x)

/-- The k-subspace M^G of G-invariant elements of a G-module M. -/
def invSubmodule {k G : Type} [Field k] [Group G] (M : GModule k G) : Submodule k M.carrier where
  carrier := { x : M.carrier | ∀ g : G, M.act g x = x }
  add_mem' := fun {x y} hx hy g => by rw [map_add, hx g, hy g]
  zero_mem' := fun g => map_zero (M.act g)
  smul_mem' := fun c {x} hx g => by rw [map_smul, hx g]

/-- Restriction of a G-equivariant linear map to G-invariants. -/
def invMap {k G : Type} [Field k] [Group G] {M N : GModule k G}
    (f : GLinearMap M N) : invSubmodule M →ₗ[k] invSubmodule N where
  toFun x := ⟨f.toLinearMap x.1, fun g => by rw [← f.map_act, x.2 g]⟩
  map_add' x y := by apply Subtype.ext; exact map_add f.toLinearMap x.1 y.1
  map_smul' c x := by apply Subtype.ext; exact map_smul f.toLinearMap c x.1

/-- The Reynolds averaging operator R_M(x) = |G|⁻¹ ∑_{g ∈ G} g • x on a G-module. -/
def reynolds {k G : Type} [Field k] [Group G] [Fintype G]
    (M : GModule k G) : M.carrier →ₗ[k] M.carrier where
  toFun x := ((Fintype.card G : k)⁻¹) • ∑ g : G, M.act g x
  map_add' x y := by
    simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c x := by
    change ((Fintype.card G : k)⁻¹) • ∑ g : G, M.act g (c • x) =
           c • (((Fintype.card G : k)⁻¹) • ∑ g : G, M.act g x)
    simp only [map_smul]
    rw [← Finset.smul_sum, smul_comm]

/-- A 1-cocycle c : G → M for group cohomology H^1(G, M). -/
def IsOneCocycle {k G : Type} [Field k] [Group G] (M : GModule k G) (c : G → M.carrier) : Prop :=
  ∀ g h : G, c (g * h) = c g + M.act g (c h)

/-- A 1-coboundary c : G → M: c(g) = g • m - m for some m ∈ M. -/
def IsOneCoboundary {k G : Type} [Field k] [Group G] (M : GModule k G) (c : G → M.carrier) : Prop :=
  ∃ m : M.carrier, ∀ g : G, c g = M.act g m - m

/-- A cochain complex of G-modules over k, indexed by ℤ. -/
structure GComplex (k G : Type) [Field k] [Group G] where
  obj : ℤ → GModule k G
  d : ∀ n : ℤ, GLinearMap (obj n) (obj (n + 1))
  d_comp_d : ∀ (n : ℤ) (x : (obj n).carrier), (d (n + 1)).toLinearMap ((d n).toLinearMap x) = 0

/-- Cocycles Z^{n+1}(C) = ker(d^{n+1}) inside C^{n+1}. -/
def cocycles {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) :
    Submodule k (C.obj (n + 1)).carrier :=
  LinearMap.ker (C.d (n + 1)).toLinearMap

/-- Differential d^n viewed as a map C^n → Z^{n+1}(C). -/
def dToCocycles {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) :
    (C.obj n).carrier →ₗ[k] cocycles C n where
  toFun x := ⟨(C.d n).toLinearMap x, C.d_comp_d n x⟩
  map_add' x y := by apply Subtype.ext; exact map_add (C.d n).toLinearMap x y
  map_smul' c x := by apply Subtype.ext; exact map_smul (C.d n).toLinearMap c x

/-- Coboundaries B^{n+1}(C) = im(d^n) inside Z^{n+1}(C). -/
def coboundaries {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) :
    Submodule k (cocycles C n) :=
  LinearMap.range (dToCocycles C n)

/-- Ordinary cohomology H^{n+1}(C) = Z^{n+1}(C) / B^{n+1}(C). -/
abbrev Cohom {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) : Type :=
  cocycles C n ⧸ coboundaries C n

/-- Induced G-action on cocycles Z^{n+1}(C). -/
def cocyclesAct {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) (g : G) :
    cocycles C n →ₗ[k] cocycles C n where
  toFun z := ⟨(C.obj (n + 1)).act g z.1, by
    change (C.d (n + 1)).toLinearMap ((C.obj (n + 1)).act g z.1) = 0
    rw [(C.d (n + 1)).map_act, z.2, map_zero]⟩
  map_add' x y := by apply Subtype.ext; exact map_add ((C.obj (n + 1)).act g) x.1 y.1
  map_smul' c x := by apply Subtype.ext; exact map_smul ((C.obj (n + 1)).act g) c x.1

/-- Induced G-module structure on ordinary cohomology H^{n+1}(C). -/
def cohomGModule {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) : GModule k G where
  carrier := Cohom C n
  act g := Submodule.mapQ (coboundaries C n) (coboundaries C n) (cocyclesAct C n g) (by
    rintro z ⟨x, rfl⟩
    refine ⟨(C.obj n).act g x, ?_⟩
    apply Subtype.ext
    exact (C.d n).map_act g x)
  act_one q := Quotient.inductionOn q fun z => by
    have h : cocyclesAct C n 1 z = z := by apply Subtype.ext; exact (C.obj (n + 1)).act_one z.1
    exact congrArg Submodule.Quotient.mk h
  act_mul g₁ g₂ q := Quotient.inductionOn q fun z => by
    have h : cocyclesAct C n (g₁ * g₂) z = cocyclesAct C n g₁ (cocyclesAct C n g₂ z) := by
      apply Subtype.ext; exact (C.obj (n + 1)).act_mul g₁ g₂ z.1
    exact congrArg Submodule.Quotient.mk h

/-- Cocycles Z^{n+1}(C^G) of the G-invariant subcomplex C^G. -/
def invCocycles {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) :
    Submodule k (invSubmodule (C.obj (n + 1))) :=
  LinearMap.ker (invMap (C.d (n + 1)))

/-- Differential d^n on G-invariants viewed as a map (C^n)^G → Z^{n+1}(C^G). -/
def invDToCocycles {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) :
    invSubmodule (C.obj n) →ₗ[k] invCocycles C n where
  toFun x := ⟨invMap (C.d n) x, by
    change invMap (C.d (n + 1)) (invMap (C.d n) x) = 0
    apply Subtype.ext
    exact C.d_comp_d n x.1⟩
  map_add' x y := by apply Subtype.ext; exact map_add (invMap (C.d n)) x y
  map_smul' c x := by apply Subtype.ext; exact map_smul (invMap (C.d n)) c x

/-- Coboundaries B^{n+1}(C^G) = im((d^n)^G) inside Z^{n+1}(C^G). -/
def invCoboundaries {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) :
    Submodule k (invCocycles C n) :=
  LinearMap.range (invDToCocycles C n)

/-- Cohomology H^{n+1}(C^G) of the G-invariant subcomplex. -/
abbrev CohomInv {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) : Type :=
  invCocycles C n ⧸ invCoboundaries C n

/-- Inclusion of invariant cocycles into ordinary cocycles. -/
def invCocyclesToCocycles {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) :
    invCocycles C n →ₗ[k] cocycles C n where
  toFun z := ⟨z.1.1, congrArg Subtype.val z.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical comparison map H^{n+1}(C^G) → (H^{n+1}(C))^G. -/
def cohomComparison {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) :
    CohomInv C n →ₗ[k] invSubmodule (cohomGModule C n) :=
  Submodule.liftQ (invCoboundaries C n)
    { toFun := fun z =>
        ⟨Submodule.Quotient.mk (invCocyclesToCocycles C n z), fun g => by
          have h : cocyclesAct C n g (invCocyclesToCocycles C n z) = invCocyclesToCocycles C n z := by
            apply Subtype.ext; exact z.1.2 g
          exact congrArg Submodule.Quotient.mk h⟩
      map_add' := fun x y => by apply Subtype.ext; rfl
      map_smul' := fun c x => by apply Subtype.ext; rfl }
    (by
      rintro z ⟨x, rfl⟩
      apply Subtype.ext
      change Submodule.Quotient.mk (invCocyclesToCocycles C n (invDToCocycles C n x)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨x.1, rfl⟩)

/-- A morphism of cochain complexes of G-modules. -/
structure GComplexMap {k G : Type} [Field k] [Group G] (C D : GComplex k G) where
  f : ∀ n : ℤ, GLinearMap (C.obj n) (D.obj n)
  comm : ∀ (n : ℤ) (x : (C.obj n).carrier),
    (f (n + 1)).toLinearMap ((C.d n).toLinearMap x) = (D.d n).toLinearMap ((f n).toLinearMap x)

/-- Induced map on ordinary cohomology H^{n+1}(C) → H^{n+1}(D). -/
def inducedCohomMap {k G : Type} [Field k] [Group G] {C D : GComplex k G}
    (φ : GComplexMap C D) (n : ℤ) : Cohom C n →ₗ[k] Cohom D n :=
  Submodule.mapQ (coboundaries C n) (coboundaries D n)
    { toFun := fun z => ⟨(φ.f (n + 1)).toLinearMap z.1, by
        change (D.d (n + 1)).toLinearMap ((φ.f (n + 1)).toLinearMap z.1) = 0
        rw [← φ.comm (n + 1) z.1, z.2, map_zero]⟩
      map_add' := fun x y => by apply Subtype.ext; exact map_add (φ.f (n + 1)).toLinearMap x.1 y.1
      map_smul' := fun c x => by apply Subtype.ext; exact map_smul (φ.f (n + 1)).toLinearMap c x.1 }
    (by
      rintro z ⟨x, rfl⟩
      refine ⟨(φ.f n).toLinearMap x, ?_⟩
      apply Subtype.ext
      exact (φ.comm n x).symm)

/-- Induced map on invariant-subcomplex cohomology H^{n+1}(C^G) → H^{n+1}(D^G). -/
def inducedCohomInvMap {k G : Type} [Field k] [Group G] {C D : GComplex k G}
    (φ : GComplexMap C D) (n : ℤ) : CohomInv C n →ₗ[k] CohomInv D n :=
  Submodule.mapQ (invCoboundaries C n) (invCoboundaries D n)
    { toFun := fun z => ⟨invMap (φ.f (n + 1)) z.1, by
        change invMap (D.d (n + 1)) (invMap (φ.f (n + 1)) z.1) = 0
        apply Subtype.ext
        change (D.d (n + 1)).toLinearMap ((φ.f (n + 1)).toLinearMap z.1.1) = 0
        have hz : (C.d (n + 1)).toLinearMap z.1.1 = 0 := congrArg Subtype.val z.2
        rw [← φ.comm (n + 1) z.1.1, hz, map_zero]⟩
      map_add' := fun x y => by apply Subtype.ext; exact map_add (invMap (φ.f (n + 1))) x.1 y.1
      map_smul' := fun c x => by apply Subtype.ext; exact map_smul (invMap (φ.f (n + 1))) c x.1 }
    (by
      rintro z ⟨x, rfl⟩
      refine ⟨invMap (φ.f n) x, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact (φ.comm n x.1).symm)

/-- Cyclic group of order p (for p ≥ 2) realized concretely on Fin p with modular addition. -/
structure CyclicGroup (p : ℕ) (hp : 2 ≤ p) where
  val : Fin p

instance {p : ℕ} {hp : 2 ≤ p} : One (CyclicGroup p hp) where
  one := ⟨⟨0, by omega⟩⟩

instance {p : ℕ} {hp : 2 ≤ p} : Mul (CyclicGroup p hp) where
  mul a b := ⟨⟨(a.val.1 + b.val.1) % p, Nat.mod_lt _ (by omega)⟩⟩

instance {p : ℕ} {hp : 2 ≤ p} : Inv (CyclicGroup p hp) where
  inv a := ⟨⟨(p - a.val.1) % p, Nat.mod_lt _ (by omega)⟩⟩

instance {p : ℕ} {hp : 2 ≤ p} : Group (CyclicGroup p hp) where
  mul_assoc a b c := by
    cases a with | mk va =>
    cases b with | mk vb =>
    cases c with | mk vc =>
    change CyclicGroup.mk ⟨((va.1 + vb.1) % p + vc.1) % p, _⟩ =
           CyclicGroup.mk ⟨(va.1 + (vb.1 + vc.1) % p) % p, _⟩
    congr 1; apply Fin.ext
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
  one_mul a := by
    cases a with | mk va =>
    change CyclicGroup.mk ⟨(0 + va.1) % p, _⟩ = CyclicGroup.mk va
    congr 1; apply Fin.ext
    simp [Nat.mod_eq_of_lt va.2]
  mul_one a := by
    cases a with | mk va =>
    change CyclicGroup.mk ⟨(va.1 + 0) % p, _⟩ = CyclicGroup.mk va
    congr 1; apply Fin.ext
    simp [Nat.mod_eq_of_lt va.2]
  inv_mul_cancel a := by
    cases a with | mk va =>
    change CyclicGroup.mk ⟨((p - va.1) % p + va.1) % p, _⟩ = CyclicGroup.mk ⟨0, _⟩
    congr 1; apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt va.2), Nat.mod_self]

/-- Regular representation k^p of CyclicGroup p hp via cyclic coordinate shift. -/
def regularGModule (k : Type) [Field k] (p : ℕ) (hp : 2 ≤ p) : GModule k (CyclicGroup p hp) where
  carrier := Fin p → k
  act g :=
    { toFun := fun v i => v ⟨(i.1 + g.val.1) % p, Nat.mod_lt _ (by omega)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  act_one v := by
    funext i
    show v ⟨(i.1 + 0) % p, _⟩ = v i
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.2]
  act_mul g₁ g₂ v := by
    funext i
    show v ⟨(i.1 + (g₁.val.1 + g₂.val.1) % p) % p, _⟩ =
         v ⟨((i.1 + g₁.val.1) % p + g₂.val.1) % p, _⟩
    congr 1; apply Fin.ext
    simp only [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

/-- Trivial G-module structure on k. -/
def trivialGModule (k G : Type) [Field k] [Group G] : GModule k G where
  carrier := k
  act _ := LinearMap.id
  act_one _ := rfl
  act_mul _ _ _ := rfl

/-- Zero G-module on PUnit. -/
def zeroGModule (k G : Type) [Field k] [Group G] : GModule k G where
  carrier := PUnit
  act _ := LinearMap.id
  act_one _ := rfl
  act_mul _ _ _ := rfl

/-- Degree-wise objects of the augmentation complex 0 → k^p → k → 0. -/
def augObj (k : Type) [Field k] (p : ℕ) (hp : 2 ≤ p) : ℤ → GModule k (CyclicGroup p hp)
  | (0 : ℤ) => regularGModule k p hp
  | (1 : ℤ) => trivialGModule k (CyclicGroup p hp)
  | _ => zeroGModule k (CyclicGroup p hp)

/-- Two-term augmentation cochain complex 0 → k^p → k → 0 (in degrees 0 → 1) for CyclicGroup p. -/
def augComplex (k : Type) [Field k] (p : ℕ) (hp : 2 ≤ p) : GComplex k (CyclicGroup p hp) where
  obj := augObj k p hp
  d
    | (0 : ℤ) =>
      { toLinearMap :=
          { toFun := fun (v : Fin p → k) => ∑ i : Fin p, v i
            map_add' := fun _ _ => Finset.sum_add_distrib
            map_smul' := fun c v => by
              change (∑ i : Fin p, c • v i) = c • ∑ i : Fin p, v i
              exact (Finset.smul_sum).symm }
        map_act := fun g x => by
          let e : Fin p ≃ Fin p :=
            { toFun := fun i => ⟨(i.1 + g.val.1) % p, Nat.mod_lt _ (by omega)⟩
              invFun := fun i => ⟨(i.1 + (p - g.val.1)) % p, Nat.mod_lt _ (by omega)⟩
              left_inv := fun i => by
                apply Fin.ext
                dsimp only
                rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_cancel' (Nat.le_of_lt g.val.2),
                    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
              right_inv := fun i => by
                apply Fin.ext
                dsimp only
                rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (Nat.le_of_lt g.val.2),
                    Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
          exact Fintype.sum_equiv e (fun i => x (e i)) x (fun _ => rfl) }
    | (Int.ofNat (_ + 1)) =>
      { toLinearMap := 0
        map_act := fun _ _ => (map_zero _).symm }
    | (Int.negSucc _) =>
      { toLinearMap := 0
        map_act := fun _ _ => (map_zero _).symm }
  d_comp_d n x := by
    cases n with
    | ofNat m =>
      cases m with
      | zero => rfl
      | succ m' => rfl
    | negSucc m =>
      cases m with
      | zero =>
        change (∑ i : Fin p, (0 : Fin p → k) i) = 0
        simp
      | succ m' => rfl

/-- Main theorem for MO 155161:
1. For any finite group G and field k with (|G| : k) ≠ 0, the Reynolds operator is a natural
   G-invariant k-linear projection onto M^G, (-)^G is exact on G-modules (preserving exactness
   and surjectivity), and H^1(G, M) = 0.
2. For any cochain complex C^• of G-modules over k and any degree n ∈ ℤ, the canonical comparison
   map H^{n+1}(C^G) → (H^{n+1}(C))^G is bijective (a k-linear isomorphism).
3. Every G-equivariant quasi-isomorphism f : C^• → D^• restricts to a quasi-isomorphism on
   G-invariant subcomplexes.
4. Sharpness: for any p ≥ 2 and field k with (p : k) = 0, the augmentation complex of the cyclic
   group of order p satisfies (H^1(C))^G = 0 while H^1(C^G) ≠ 0, so no k-linear isomorphism
   H^1(C^G) ≃ (H^1(C))^G exists. -/
theorem main :
    -- Part 1: Reynolds operator, exactness of (-)^G, and vanishing of H^1(G, M)
    (∀ {k G : Type} [Field k] [Group G] [Fintype G],
      (Fintype.card G : k) ≠ 0 →
      (∀ (M : GModule k G) (x : M.carrier) (g : G), M.act g (reynolds M x) = reynolds M x) ∧
      (∀ (M : GModule k G) (x : M.carrier), (∀ g : G, M.act g x = x) → reynolds M x = x) ∧
      (∀ (M N : GModule k G) (f : GLinearMap M N) (x : M.carrier),
        f.toLinearMap (reynolds M x) = reynolds N (f.toLinearMap x)) ∧
      (∀ (A B C : GModule k G) (f : GLinearMap A B) (g : GLinearMap B C),
        LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap →
        LinearMap.range (invMap f) = LinearMap.ker (invMap g)) ∧
      (∀ (M N : GModule k G) (f : GLinearMap M N),
        Function.Surjective f.toLinearMap → Function.Surjective (invMap f)) ∧
      (∀ (M : GModule k G) (c : G → M.carrier),
        IsOneCocycle M c → IsOneCoboundary M c)) ∧
    -- Part 2: (-)^G commutes with cohomology of every cochain complex of G-modules
    (∀ {k G : Type} [Field k] [Group G] [Fintype G],
      (Fintype.card G : k) ≠ 0 →
      ∀ (C : GComplex k G) (n : ℤ),
        Function.Bijective (cohomComparison C n)) ∧
    -- Part 3: (-)^G preserves quasi-isomorphisms of cochain complexes of G-modules
    (∀ {k G : Type} [Field k] [Group G] [Fintype G],
      (Fintype.card G : k) ≠ 0 →
      ∀ {C D : GComplex k G} (φ : GComplexMap C D),
        (∀ n : ℤ, Function.Bijective (inducedCohomMap φ n)) →
        (∀ n : ℤ, Function.Bijective (inducedCohomInvMap φ n))) ∧
    -- Part 4: Sharpness when char(k) ∣ |G|
    (∀ (k : Type) [Field k] (p : ℕ) (hp : 2 ≤ p),
      (p : k) = 0 →
      (∀ x : invSubmodule (cohomGModule (augComplex k p hp) 0), x = 0) ∧
      (∃ y : CohomInv (augComplex k p hp) 0, y ≠ 0) ∧
      IsEmpty (CohomInv (augComplex k p hp) 0 ≃ₗ[k]
        invSubmodule (cohomGModule (augComplex k p hp) 0))) := by
  sorry

end OMA.S_mo_155161
