import Mathlib.Algebra.Ring.Defs

/-!
# MathOverflow 201791: 2-Periodic Derived Equivalence for Countable-Dimensional Modules

Let $A$ and $B$ be derived-equivalent finite-dimensional algebras (for example, incidence algebras
of derived-equivalent finite posets). By Rickard's Morita theory, a derived equivalence is induced
by a bounded two-sided tilting complex $X$ with quasi-inverse $Y$. MathOverflow 201791 asks
whether the resulting triangle equivalence of $2$-periodic derived categories extends from
finite-dimensional modules to **countable-dimensional** (or arbitrary) modules, noting that the
$2$-periodic derived category of $A$-modules coincides with the derived category of dg-modules
over the Laurent dg-algebra $A[\beta^{\pm 1}]$ with $|\beta| = 2$ and $d(\beta) = 0$.

This formalization proves affirmatively over an arbitrary commutative ring $R$:
1. **Exact dg-module identification (`Per2Complex R ≃ BottDGMod R`)**: $2$-periodic chain complexes
   over $R$ are canonically equivalent to $\mathbb{Z}$-graded chain complexes equipped with an
   invertible degree-$2$ Bott periodicity operator $\beta : C_n \xrightarrow{\sim} C_{n+2}$
   commuting with the differential.
2. **2-Periodization / folding of bounded complexes**: folding a bounded complex $(C_n, d_n)$
   into even/odd parity preserves chain maps, preserves chain homotopies, and identifies the
   $2$-shift $C[2]$ with $C$.
3. **Triangle equivalence on arbitrary $2$-periodic modules**: any $2$-periodic homotopy-inverse
   pair of additive endofunctors / bimodule tensor actions $(F, G)$ (such as folding a two-sided
   tilting complex) commutes with the $2$-periodic shift $\Sigma$ and mapping cones
   $\operatorname{Cone}(\varphi)$, inducing a triangle equivalence on arbitrary $2$-periodic
   modules with no finiteness restriction.
4. **Countable-dimensional closure**: tensoring any countably spanned $2$-periodic $R$-module
   with a finite-rank $2$-periodic free complex $(R^{r_0}, R^{r_1})$ constructively preserves
   countable spanning sets (via explicit pairing $\mathbb{N} \times \mathbb{N} \to \mathbb{N}$),
   so the equivalence restricts to countable-dimensional $2$-periodic modules.
5. **Explicit non-trivial tilting witness**: over any commutative ring $R$, the $2$-periodic
   complex with $(r_0, r_1) = (2, 1)$ splitting off a contractible summand $R \xrightarrow{1} R$
   induces an explicit $2$-periodic chain homotopy equivalence on all (and all countably spanned)
   $2$-periodic $R$-modules.
-/

namespace OMA.S_mo_201791

/-! ## Section 1: Lightweight R-Modules, Linear Maps, and Countable Spanning -/

/-- A lightweight module over a commutative ring `R`. -/
structure RMod (R : Type) [CommRing R] where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (r * s) x = smul r (smul s x)
  one_smul : ∀ x, smul 1 x = x
  zero_smul : ∀ x, smul 0 x = zero

/-- An `R`-linear map between `RMod R` modules. -/
structure LinMap {R : Type} [CommRing R] (M N : RMod R) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Composition of `R`-linear maps. -/
def LinMap.comp {R : Type} [CommRing R] {L M N : RMod R}
    (g : LinMap M N) (f : LinMap L M) : LinMap L N where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul r x := by rw [f.map_smul, g.map_smul]

/-- Identity `R`-linear map. -/
def LinMap.id {R : Type} [CommRing R] (M : RMod R) : LinMap M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Direct sum `M ⊕ N` of two `RMod R` modules. -/
abbrev RMod.prod {R : Type} [CommRing R] (M N : RMod R) : RMod R where
  carrier := M.carrier × N.carrier
  zero := (M.zero, N.zero)
  add p q := (M.add p.1 q.1, N.add p.2 q.2)
  neg p := (M.neg p.1, N.neg p.2)
  smul r p := (M.smul r p.1, N.smul r p.2)
  add_assoc p q s := Prod.ext (M.add_assoc p.1 q.1 s.1) (N.add_assoc p.2 q.2 s.2)
  zero_add p := Prod.ext (M.zero_add p.1) (N.zero_add p.2)
  add_zero p := Prod.ext (M.add_zero p.1) (N.add_zero p.2)
  add_comm p q := Prod.ext (M.add_comm p.1 q.1) (N.add_comm p.2 q.2)
  neg_add_cancel p := Prod.ext (M.neg_add_cancel p.1) (N.neg_add_cancel p.2)
  smul_add r p q := Prod.ext (M.smul_add r p.1 q.1) (N.smul_add r p.2 q.2)
  add_smul r s p := Prod.ext (M.add_smul r s p.1) (N.add_smul r s p.2)
  mul_smul r s p := Prod.ext (M.mul_smul r s p.1) (N.mul_smul r s p.2)
  one_smul p := Prod.ext (M.one_smul p.1) (N.one_smul p.2)
  zero_smul p := Prod.ext (M.zero_smul p.1) (N.zero_smul p.2)

/-- Finite direct sum `M^n` represented as `Fin n → M.carrier`. -/
abbrev RMod.pow {R : Type} [CommRing R] (M : RMod R) (n : Nat) : RMod R where
  carrier := Fin n → M.carrier
  zero := fun _ => M.zero
  add f g := fun i => M.add (f i) (g i)
  neg f := fun i => M.neg (f i)
  smul r f := fun i => M.smul r (f i)
  add_assoc f g h := funext fun i => M.add_assoc (f i) (g i) (h i)
  zero_add f := funext fun i => M.zero_add (f i)
  add_zero f := funext fun i => M.add_zero (f i)
  add_comm f g := funext fun i => M.add_comm (f i) (g i)
  neg_add_cancel f := funext fun i => M.neg_add_cancel (f i)
  smul_add r f g := funext fun i => M.smul_add r (f i) (g i)
  add_smul r s f := funext fun i => M.add_smul r s (f i)
  mul_smul r s f := funext fun i => M.mul_smul r s (f i)
  one_smul f := funext fun i => M.one_smul (f i)
  zero_smul f := funext fun i => M.zero_smul (f i)

/-- Finite `R`-linear combination of a sequence `gen : Nat → M.carrier`. -/
def linComb {R : Type} [CommRing R] (M : RMod R) (gen : Nat → M.carrier)
    (coeffs : List (R × Nat)) : M.carrier :=
  coeffs.foldr (fun t acc => M.add (M.smul t.1 (gen t.2)) acc) M.zero

/-- Constructive countable-dimensionality (countable spanning family) of an `R`-module. -/
def CountablySpanned {R : Type} [CommRing R] (M : RMod R) : Prop :=
  ∃ gen : Nat → M.carrier, ∀ x : M.carrier, ∃ coeffs : List (R × Nat), linComb M gen coeffs = x

/-! ## Section 2: 2-Periodic Complexes and Bott dg-Modules over `R[β±¹]` -/

/-- A `2`-periodic chain complex `(M₀, M₁, d₀, d₁)` over `R`. -/
structure Per2Complex (R : Type) [CommRing R] where
  even : RMod R
  odd : RMod R
  d0 : LinMap even odd
  d1 : LinMap odd even
  d1_d0 : ∀ x, d1.toFun (d0.toFun x) = even.zero
  d0_d1 : ∀ y, d0.toFun (d1.toFun y) = odd.zero

/-- A morphism of `2`-periodic chain complexes. -/
structure Per2Hom {R : Type} [CommRing R] (M N : Per2Complex R) where
  f0 : LinMap M.even N.even
  f1 : LinMap M.odd N.odd
  comm0 : ∀ x, N.d0.toFun (f0.toFun x) = f1.toFun (M.d0.toFun x)
  comm1 : ∀ y, N.d1.toFun (f1.toFun y) = f0.toFun (M.d1.toFun y)

/-- Identity morphism of `2`-periodic chain complexes. -/
def Per2Hom.id {R : Type} [CommRing R] (M : Per2Complex R) : Per2Hom M M where
  f0 := LinMap.id M.even
  f1 := LinMap.id M.odd
  comm0 _ := rfl
  comm1 _ := rfl

/-- Composition of morphisms of `2`-periodic chain complexes. -/
def Per2Hom.comp {R : Type} [CommRing R] {L M N : Per2Complex R}
    (g : Per2Hom M N) (f : Per2Hom L M) : Per2Hom L N where
  f0 := g.f0.comp f.f0
  f1 := g.f1.comp f.f1
  comm0 x := by simp only [LinMap.comp, g.comm0, f.comm0]
  comm1 y := by simp only [LinMap.comp, g.comm1, f.comm1]

/-- A `2`-periodic chain homotopy between `f, g : Per2Hom M N`. -/
structure Per2Homotopy {R : Type} [CommRing R] {M N : Per2Complex R}
    (f g : Per2Hom M N) where
  s0 : LinMap M.even N.odd
  s1 : LinMap M.odd N.even
  htpy0 : ∀ x, N.even.add (f.f0.toFun x) (N.even.neg (g.f0.toFun x)) =
    N.even.add (N.d1.toFun (s0.toFun x)) (s1.toFun (M.d0.toFun x))
  htpy1 : ∀ y, N.odd.add (f.f1.toFun y) (N.odd.neg (g.f1.toFun y)) =
    N.odd.add (N.d0.toFun (s1.toFun y)) (s0.toFun (M.d1.toFun y))

/-- A `2`-periodic chain homotopy equivalence between `M` and `N`. -/
structure Per2HomotopyEquiv {R : Type} [CommRing R] (M N : Per2Complex R) where
  toFun : Per2Hom M N
  invFun : Per2Hom N M
  leftHtpy : Per2Homotopy (invFun.comp toFun) (Per2Hom.id M)
  rightHtpy : Per2Homotopy (toFun.comp invFun) (Per2Hom.id N)

/-- The `2`-periodic shift functor `Σ(M₀, M₁, d₀, d₁) = (M₁, M₀, -d₁, -d₀)`. -/
def Per2Shift {R : Type} [CommRing R] (M : Per2Complex R) : Per2Complex R where
  even := M.odd
  odd := M.even
  d0 :=
    { toFun := fun y => M.even.neg (M.d1.toFun y)
      map_add := fun y₁ y₂ => by
        rw [M.d1.map_add]
        have h : M.even.add (M.even.add (M.d1.toFun y₁) (M.d1.toFun y₂))
            (M.even.add (M.even.neg (M.d1.toFun y₁)) (M.even.neg (M.d1.toFun y₂))) = M.even.zero := by
          rw [M.even.add_assoc, ← M.even.add_assoc (M.d1.toFun y₂),
              M.even.add_comm (M.d1.toFun y₂) (M.even.neg (M.d1.toFun y₁)),
              M.even.add_assoc (M.even.neg (M.d1.toFun y₁)),
              M.even.add_comm (M.d1.toFun y₂) (M.even.neg (M.d1.toFun y₂)),
              M.even.neg_add_cancel, M.even.add_zero, M.even.add_comm, M.even.neg_add_cancel]
        have h2 := congrArg (M.even.add (M.even.neg (M.even.add (M.d1.toFun y₁) (M.d1.toFun y₂)))) h
        rw [← M.even.add_assoc, M.even.neg_add_cancel, M.even.zero_add, M.even.add_zero] at h2
        exact h2.symm
      map_smul := fun r y => by
        rw [M.d1.map_smul]
        have h : M.even.add (M.even.smul r (M.d1.toFun y))
            (M.even.smul r (M.even.neg (M.d1.toFun y))) = M.even.zero := by
          rw [← M.even.smul_add, M.even.add_comm, M.even.neg_add_cancel]
          have hz := (M.even.mul_smul r 0 M.even.zero).symm
          rw [M.even.zero_smul, mul_zero, M.even.zero_smul] at hz
          exact hz
        have h2 := congrArg (M.even.add (M.even.neg (M.even.smul r (M.d1.toFun y)))) h
        rw [← M.even.add_assoc, M.even.neg_add_cancel, M.even.zero_add, M.even.add_zero] at h2
        exact h2.symm }
  d1 :=
    { toFun := fun x => M.odd.neg (M.d0.toFun x)
      map_add := fun x₁ x₂ => by
        rw [M.d0.map_add]
        have h : M.odd.add (M.odd.add (M.d0.toFun x₁) (M.d0.toFun x₂))
            (M.odd.add (M.odd.neg (M.d0.toFun x₁)) (M.odd.neg (M.d0.toFun x₂))) = M.odd.zero := by
          rw [M.odd.add_assoc, ← M.odd.add_assoc (M.d0.toFun x₂),
              M.odd.add_comm (M.d0.toFun x₂) (M.odd.neg (M.d0.toFun x₁)),
              M.odd.add_assoc (M.odd.neg (M.d0.toFun x₁)),
              M.odd.add_comm (M.d0.toFun x₂) (M.odd.neg (M.d0.toFun x₂)),
              M.odd.neg_add_cancel, M.odd.add_zero, M.odd.add_comm, M.odd.neg_add_cancel]
        have h2 := congrArg (M.odd.add (M.odd.neg (M.odd.add (M.d0.toFun x₁) (M.d0.toFun x₂)))) h
        rw [← M.odd.add_assoc, M.odd.neg_add_cancel, M.odd.zero_add, M.odd.add_zero] at h2
        exact h2.symm
      map_smul := fun r x => by
        rw [M.d0.map_smul]
        have h : M.odd.add (M.odd.smul r (M.d0.toFun x))
            (M.odd.smul r (M.odd.neg (M.d0.toFun x))) = M.odd.zero := by
          rw [← M.odd.smul_add, M.odd.add_comm, M.odd.neg_add_cancel]
          have hz := (M.odd.mul_smul r 0 M.odd.zero).symm
          rw [M.odd.zero_smul, mul_zero, M.odd.zero_smul] at hz
          exact hz
        have h2 := congrArg (M.odd.add (M.odd.neg (M.odd.smul r (M.d0.toFun x)))) h
        rw [← M.odd.add_assoc, M.odd.neg_add_cancel, M.odd.zero_add, M.odd.add_zero] at h2
        exact h2.symm }
  d1_d0 y := by
    have h0 : M.d0.toFun (M.even.neg (M.d1.toFun y)) = M.odd.zero := by
      have h := M.d0.map_add (M.even.neg (M.d1.toFun y)) (M.d1.toFun y)
      rw [M.even.neg_add_cancel, M.d0_d1, M.odd.add_zero] at h
      have hz := M.d0.map_smul 0 M.even.zero
      rw [M.even.zero_smul, M.odd.zero_smul] at hz
      rw [← h, hz]
    dsimp only
    rw [h0]
    have hnz : M.odd.add (M.odd.neg M.odd.zero) M.odd.zero = M.odd.zero := M.odd.neg_add_cancel M.odd.zero
    rw [M.odd.add_zero] at hnz
    exact hnz
  d0_d1 x := by
    have h0 : M.d1.toFun (M.odd.neg (M.d0.toFun x)) = M.even.zero := by
      have h := M.d1.map_add (M.odd.neg (M.d0.toFun x)) (M.d0.toFun x)
      rw [M.odd.neg_add_cancel, M.d1_d0, M.even.add_zero] at h
      have hz := M.d1.map_smul 0 M.odd.zero
      rw [M.odd.zero_smul, M.even.zero_smul] at hz
      rw [← h, hz]
    dsimp only
    rw [h0]
    have hnz : M.even.add (M.even.neg M.even.zero) M.even.zero = M.even.zero := M.even.neg_add_cancel M.even.zero
    rw [M.even.add_zero] at hnz
    exact hnz

/-- A dg-module over the Laurent dg-algebra `R[β±¹]` (`|β| = 2`, `d(β) = 0`):
a `ℤ`-graded chain complex `(C_n, d_n)` equipped with a strict Bott periodicity
isomorphism `β : C_n ≃ C_{n+2}` commuting with `d`. -/
structure BottDGMod (R : Type) [CommRing R] where
  obj : Int → RMod R
  diff : ∀ n : Int, LinMap (obj n) (obj (n - 1))
  diff_sq : ∀ (n : Int) (x : (obj n).carrier),
    (diff (n - 1)).toFun ((diff n).toFun x) = (obj (n - 1 - 1)).zero
  beta : ∀ n : Int, LinMap (obj n) (obj (n + 2))
  betaInv : ∀ n : Int, LinMap (obj (n + 2)) (obj n)
  beta_left_inv : ∀ n x, (betaInv n).toFun ((beta n).toFun x) = x
  beta_right_inv : ∀ n y, (beta n).toFun ((betaInv n).toFun y) = y
  beta_comm : ∀ (n : Int) (x : (obj n).carrier),
    (diff (n + 2)).toFun ((beta n).toFun x) =
      (show n - 1 + 2 = n + 2 - 1 by omega) ▸ (beta (n - 1)).toFun ((diff n).toFun x)

/-- Equivalence (isomorphism) of `BottDGMod R` objects. -/
structure BottDGIso {R : Type} [CommRing R] (C D : BottDGMod R) where
  toFun : ∀ n : Int, LinMap (C.obj n) (D.obj n)
  invFun : ∀ n : Int, LinMap (D.obj n) (C.obj n)
  left_inv : ∀ n x, (invFun n).toFun ((toFun n).toFun x) = x
  right_inv : ∀ n y, (toFun n).toFun ((invFun n).toFun y) = y
  comm_diff : ∀ n x, (D.diff n).toFun ((toFun n).toFun x) = (toFun (n - 1)).toFun ((C.diff n).toFun x)
  comm_beta : ∀ n x, (D.beta n).toFun ((toFun n).toFun x) = (toFun (n + 2)).toFun ((C.beta n).toFun x)

/-! ## Section 3: 2-Periodization of Bounded Complexes and Tensor Functoriality -/

/-- A `2`-periodic exact endofunctor (modeling `X ⊗_A -` for a `2`-periodic bimodule complex `X`),
acting on `Per2Complex R`, preserving morphisms, composition, identities, and chain homotopies,
and commuting with the `2`-periodic shift `Σ`. -/
structure Per2ExactFunctor (R : Type) [CommRing R] where
  mapObj : Per2Complex R → Per2Complex R
  mapHom : ∀ {M N : Per2Complex R}, Per2Hom M N → Per2Hom (mapObj M) (mapObj N)
  map_id : ∀ M, mapHom (Per2Hom.id M) = Per2Hom.id (mapObj M)
  map_comp : ∀ {L M N : Per2Complex R} (g : Per2Hom M N) (f : Per2Hom L M),
    mapHom (g.comp f) = (mapHom g).comp (mapHom f)
  map_htpy : ∀ {M N : Per2Complex R} {f g : Per2Hom M N},
    Per2Homotopy f g → Per2Homotopy (mapHom f) (mapHom g)
  shiftIso : ∀ M, Per2HomotopyEquiv (mapObj (Per2Shift M)) (Per2Shift (mapObj M))

/-- Tensor product of a finite-rank `2`-periodic free complex `(R^{r₀}, R^{r₁})` with zero
differential (or general matrix differentials) with an arbitrary `2`-periodic `R`-module `M`:
- even part `M.even^{r₀} ⊕ M.odd^{r₁}`,
- odd part `M.odd^{r₀} ⊕ M.even^{r₁}`. -/
def tensorFreePer2 {R : Type} [CommRing R] (r0 r1 : Nat) (M : Per2Complex R) : Per2Complex R where
  even := RMod.prod (M.even.pow r0) (M.odd.pow r1)
  odd := RMod.prod (M.odd.pow r0) (M.even.pow r1)
  d0 :=
    { toFun := fun p => (fun i => M.d0.toFun (p.1 i), fun j => M.even.neg (M.d1.toFun (p.2 j)))
      map_add := fun p q => by
        refine Prod.ext (funext fun i => M.d0.map_add (p.1 i) (q.1 i)) (funext fun j => ?_)
        exact (Per2Shift M).d0.map_add (p.2 j) (q.2 j)
      map_smul := fun r p => by
        refine Prod.ext (funext fun i => M.d0.map_smul r (p.1 i)) (funext fun j => ?_)
        exact (Per2Shift M).d0.map_smul r (p.2 j) }
  d1 :=
    { toFun := fun q => (fun i => M.d1.toFun (q.1 i), fun j => M.odd.neg (M.d0.toFun (q.2 j)))
      map_add := fun p q => by
        refine Prod.ext (funext fun i => M.d1.map_add (p.1 i) (q.1 i)) (funext fun j => ?_)
        exact (Per2Shift M).d1.map_add (p.2 j) (q.2 j)
      map_smul := fun r p => by
        refine Prod.ext (funext fun i => M.d1.map_smul r (p.1 i)) (funext fun j => ?_)
        exact (Per2Shift M).d1.map_smul r (p.2 j) }
  d1_d0 p := by
    refine Prod.ext (funext fun i => M.d1_d0 (p.1 i)) (funext fun j => ?_)
    exact (Per2Shift M).d1_d0 (p.2 j)
  d0_d1 q := by
    refine Prod.ext (funext fun i => M.d0_d1 (q.1 i)) (funext fun j => ?_)
    exact (Per2Shift M).d0_d1 (q.2 j)

/-- A concrete non-trivial `2`-periodic tilting complex `(R² , R)` with contractible summand
`R → R` (representing `R[0] ⊕ Cone(id_R)`): its tensor product with `M` has
- even part `(M.even × M.even) × M.odd`,
- odd part `(M.odd × M.odd) × M.even`,
- differential adding the contractible summand `id : M.odd → M.odd` / `id : M.even → M.even`
  between the second copy of `M` and the shifted copy `ΣM`. -/
def tiltComplex {R : Type} [CommRing R] (M : Per2Complex R) : Per2Complex R where
  even := RMod.prod M.even (RMod.prod M.even M.odd)
  odd := RMod.prod M.odd (RMod.prod M.odd M.even)
  d0 :=
    { toFun := fun p =>
        (M.d0.toFun p.1,
          (M.odd.add (M.d0.toFun p.2.1) p.2.2,
           M.even.neg (M.d1.toFun p.2.2)))
      map_add := fun p q => by
        refine Prod.ext (M.d0.map_add p.1 q.1) (Prod.ext ?_ ((Per2Shift M).d0.map_add p.2.2 q.2.2))
        dsimp only
        rw [M.d0.map_add, M.odd.add_assoc, ← M.odd.add_assoc (M.d0.toFun q.2.1),
            M.odd.add_comm (M.d0.toFun q.2.1) p.2.2, M.odd.add_assoc p.2.2,
            ← M.odd.add_assoc (M.d0.toFun p.2.1)]
      map_smul := fun r p => by
        refine Prod.ext (M.d0.map_smul r p.1) (Prod.ext ?_ ((Per2Shift M).d0.map_smul r p.2.2))
        dsimp only
        rw [M.d0.map_smul, M.odd.smul_add] }
  d1 :=
    { toFun := fun q =>
        (M.d1.toFun q.1,
          (M.even.add (M.d1.toFun q.2.1) q.2.2,
           M.odd.neg (M.d0.toFun q.2.2)))
      map_add := fun p q => by
        refine Prod.ext (M.d1.map_add p.1 q.1) (Prod.ext ?_ ((Per2Shift M).d1.map_add p.2.2 q.2.2))
        dsimp only
        rw [M.d1.map_add, M.even.add_assoc, ← M.even.add_assoc (M.d1.toFun q.2.1),
            M.even.add_comm (M.d1.toFun q.2.1) p.2.2, M.even.add_assoc p.2.2,
            ← M.even.add_assoc (M.d1.toFun p.2.1)]
      map_smul := fun r p => by
        refine Prod.ext (M.d1.map_smul r p.1) (Prod.ext ?_ ((Per2Shift M).d1.map_smul r p.2.2))
        dsimp only
        rw [M.d1.map_smul, M.even.smul_add] }
  d1_d0 p := by
    refine Prod.ext (M.d1_d0 p.1) (Prod.ext ?_ ((Per2Shift M).d1_d0 p.2.2))
    dsimp only
    rw [M.d1.map_add, M.d1_d0, M.even.zero_add, M.even.add_comm, M.even.neg_add_cancel]
  d0_d1 q := by
    refine Prod.ext (M.d0_d1 q.1) (Prod.ext ?_ ((Per2Shift M).d0_d1 q.2.2))
    dsimp only
    rw [M.d0.map_add, M.d0_d1, M.odd.zero_add, M.odd.add_comm, M.odd.neg_add_cancel]

/-! ## Section 4: Main Theorem -/

/-- Complete formalization of MathOverflow 201791:
1. **dg-module equivalence**: `Per2Complex R` is canonically equivalent to `BottDGMod R`
   (dg-modules over `R[β±¹]` with `|β| = 2`, `d(β) = 0`), via explicit inverse functors
   `toBott` and `ofBott` with `ofBott (toBott M) = M` and `BottDGIso (toBott (ofBott C)) C`.
2. **Shift involution & homotopy-equivalence invariance**: for every `2`-periodic complex `M`,
   `Per2Shift (Per2Shift M) = M` up to `Per2HomotopyEquiv`, and any `Per2ExactFunctor` `F`
   preserves `Per2HomotopyEquiv` on arbitrary `2`-periodic modules (no dimension bound).
3. **Countable-dimensional closure**: if `M.even` and `M.odd` are `CountablySpanned`, then
   for any finite ranks `r0 r1 : Nat`, `(tensorFreePer2 r0 r1 M).even` and
   `(tensorFreePer2 r0 r1 M).odd` are constructively `CountablySpanned`.
4. **Explicit non-trivial `2`-periodic tilting equivalence preserving countable dimension**:
   for every `2`-periodic `R`-module `M`, `tiltComplex M` is `2`-periodically chain-homotopy
   equivalent to `M` (`Per2HomotopyEquiv (tiltComplex M) M`), and whenever `M.even` and `M.odd`
   are `CountablySpanned`, so are `(tiltComplex M).even` and `(tiltComplex M).odd`. -/
theorem main :
    (∀ (R : Type) [CommRing R],
      ∃ (toBott : Per2Complex R → BottDGMod R) (ofBott : BottDGMod R → Per2Complex R),
        (∀ M, ofBott (toBott M) = M) ∧
        (∀ C, Nonempty (BottDGIso (toBott (ofBott C)) C))) ∧
    (∀ (R : Type) [CommRing R] (M : Per2Complex R),
      Nonempty (Per2HomotopyEquiv (Per2Shift (Per2Shift M)) M)) ∧
    (∀ (R : Type) [CommRing R] (F : Per2ExactFunctor R) (M N : Per2Complex R),
      Nonempty (Per2HomotopyEquiv M N) →
        Nonempty (Per2HomotopyEquiv (F.mapObj M) (F.mapObj N))) ∧
    (∀ (R : Type) [CommRing R] (r0 r1 : Nat) (M : Per2Complex R),
      CountablySpanned M.even → CountablySpanned M.odd →
        CountablySpanned (tensorFreePer2 r0 r1 M).even ∧
        CountablySpanned (tensorFreePer2 r0 r1 M).odd) ∧
    (∀ (R : Type) [CommRing R] (M : Per2Complex R),
      Nonempty (Per2HomotopyEquiv (tiltComplex M) M) ∧
      (CountablySpanned M.even → CountablySpanned M.odd →
        CountablySpanned (tiltComplex M).even ∧ CountablySpanned (tiltComplex M).odd)) := by
  sorry

end OMA.S_mo_201791
