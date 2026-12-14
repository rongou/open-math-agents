import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Surjective Inverse Systems in the Derived Category of Inverse Systems (`mo-487570`)

Consider an inverse system of rings $(A_n, \rho_n : A_{n+1} \to A_n)_{n \in \mathbb{N}}$ and the
abelian category $\mathrm{Mod}(\mathbb{N}, (A_n))$ of inverse systems $(M_n)_{n \in \mathbb{N}}$
of abelian groups where each $M_n$ is an $A_n$-module and each transition map $M_{n+1} \to M_n$
is $A_{n+1}$-semilinear along $\rho_n$.

Following Stacks Project Tag `091F`, given any cochain complex $K^\bullet = (K_n^\bullet)$ in
$\mathrm{Mod}(\mathbb{N}, (A_n))$, one constructs inductively a surjective inverse system of
complexes $M^\bullet = (M_n^\bullet)$ and a morphism of complexes of inverse systems
$\psi = (\psi_n) : K^\bullet \to M^\bullet$ such that each $\psi_n : K_n^\bullet \to M_n^\bullet$
is a chain homotopy equivalence.

MathOverflow 487570 asks whether surjective inverse systems form an essentially surjective class
(skeleton) in the derived category $D(\mathrm{Mod}(\mathbb{N}, (A_n)))$, and specifically how the
levelwise isomorphism in $K(\mathcal{A})^{\omega^{\mathrm{op}}}$ produces an isomorphism in
$D(\mathcal{A}^{\omega^{\mathrm{op}}})$ despite the fact that $(\psi_n)$ need not admit a
homotopy inverse in $K(\mathcal{A}^{\omega^{\mathrm{op}}})$.

We formalize the complete answer in three parts:
1. **Stacks Project 091F (Surjective replacement in $D(\mathrm{Mod}(\mathbb{N}, (A_n)))$)**:
   For every inverse system of rings $A = (A_n, \rho_n)$ and every complex $K^\bullet$ in
   $\mathrm{Mod}(\mathbb{N}, (A_n))$, there exist a surjective inverse system of complexes
   $M^\bullet$ and a morphism $\psi : K^\bullet \to M^\bullet$ in
   $\mathrm{Ch}(\mathrm{Mod}(\mathbb{N}, (A_n)))$ that is both a levelwise chain homotopy
   equivalence (an isomorphism in $K(\mathrm{Mod})^{\omega^{\mathrm{op}}}$) and a
   quasi-isomorphism (hence an isomorphism in $D(\mathrm{Mod}(\mathbb{N}, (A_n)))$).
2. **Why lifting to $K(\mathrm{Mod}(\mathbb{N}, (A_n)))$ is unnecessary**:
   Every morphism $\psi : K^\bullet \to M^\bullet$ in
   $\mathrm{Ch}(\mathrm{Mod}(\mathbb{N}, (A_n)))$ that is a levelwise chain homotopy equivalence
   is automatically a quasi-isomorphism (hence an isomorphism in
   $D(\mathrm{Mod}(\mathbb{N}, (A_n)))$).
3. **Obstruction in the homotopy category $K(\mathcal{A}^{\omega^{\mathrm{op}}})$**:
   For $A_n = \mathbb{Z}$ (the category $\mathcal{A}^{\omega^{\mathrm{op}}}$ of inverse systems
   of abelian groups), there exists a complex $K^\bullet$ that is **not** chain homotopy
   equivalent in $K(\mathcal{A}^{\omega^{\mathrm{op}}})$ to **any** surjective inverse system
   $M^\bullet$. In particular, there exists a morphism $\psi : K^\bullet \to M^\bullet$ into a
   surjective inverse system that is simultaneously a levelwise chain homotopy equivalence and a
   quasi-isomorphism, yet is **not** an isomorphism in $K(\mathcal{A}^{\omega^{\mathrm{op}}})$.
-/

namespace OMA.S_mo_487570

universe u

/-! ## 1. Inverse Systems of Rings and Cochain Complexes -/

/-- An inverse system of associative unital rings $(A_n, \rho_n : A_{n+1} \to A_n)_{n \in \mathbb{N}}$. -/
structure InvRingSys where
  ring : Nat → Type u
  [instRing : ∀ n, Ring (ring n)]
  map : ∀ n, ring (n + 1) →+* ring n

instance (A : InvRingSys.{u}) (n : Nat) : Ring (A.ring n) := A.instRing n

/-- The constant inverse system of rings $A_n = \mathbb{Z}$ with identity transition maps. -/
def constIntRingSys : InvRingSys.{0} where
  ring _ := Int
  instRing _ := inferInstance
  map _ := RingHom.id Int

/-- A cochain complex of $R$-modules indexed by $\mathbb{Z}$. -/
structure CochainComplex (R : Type u) [Ring R] where
  obj : Int → Type u
  [addCommGroup : ∀ k, AddCommGroup (obj k)]
  [module : ∀ k, Module R (obj k)]
  d : ∀ k, obj k → obj (k + 1)
  d_add : ∀ k x y, d k (x + y) = d k x + d k y
  d_smul : ∀ k (r : R) x, d k (r • x) = r • d k x
  d_comp_d : ∀ k x, d (k + 1) (d k x) = 0

instance {R : Type u} [Ring R] (C : CochainComplex R) (k : Int) : AddCommGroup (C.obj k) :=
  C.addCommGroup k

instance {R : Type u} [Ring R] (C : CochainComplex R) (k : Int) : Module R (C.obj k) :=
  C.module k

/-- A morphism of cochain complexes of $R$-modules. -/
structure CochainMap {R : Type u} [Ring R] (C D : CochainComplex R) where
  map : ∀ k, C.obj k → D.obj k
  map_add : ∀ k x y, map k (x + y) = map k x + map k y
  map_smul : ∀ k (r : R) x, map k (r • x) = r • map k x
  comm : ∀ k x, D.d k (map k x) = map (k + 1) (C.d k x)

/-- The identity morphism on a cochain complex. -/
def CochainMap.id {R : Type u} [Ring R] (C : CochainComplex R) : CochainMap C C where
  map _ x := x
  map_add _ _ _ := rfl
  map_smul _ _ _ := rfl
  comm _ _ := rfl

/-- Composition of morphisms of cochain complexes. -/
def CochainMap.comp {R : Type u} [Ring R] {C D E : CochainComplex R}
    (g : CochainMap D E) (f : CochainMap C D) : CochainMap C E where
  map k x := g.map k (f.map k x)
  map_add k x y := by rw [f.map_add, g.map_add]
  map_smul k r x := by rw [f.map_smul, g.map_smul]
  comm k x := by rw [g.comm, f.comm]

/-- A chain homotopy between two morphisms $f, g : C^\bullet \to D^\bullet$ of cochain complexes:
$R$-linear maps $h^k : C^{k+1} \to D^k$ satisfying
$f^{k+1}(x) - g^{k+1}(x) = d_D^k(h^k(x)) + h^{k+1}(d_C^{k+1}(x))$. -/
structure ChainHomotopy {R : Type u} [Ring R] {C D : CochainComplex R}
    (f g : CochainMap C D) where
  hom : ∀ k, C.obj (k + 1) → D.obj k
  hom_add : ∀ k x y, hom k (x + y) = hom k x + hom k y
  hom_smul : ∀ k (r : R) x, hom k (r • x) = r • hom k x
  homotopy_eq : ∀ k x,
    f.map (k + 1) x - g.map (k + 1) x = D.d k (hom k x) + hom (k + 1) (C.d (k + 1) x)

/-- A morphism of cochain complexes is a chain homotopy equivalence (isomorphism in $K(R\text{-Mod})$). -/
def IsChainHomotopyEquiv {R : Type u} [Ring R] {C D : CochainComplex R}
    (f : CochainMap C D) : Prop :=
  ∃ g : CochainMap D C,
    Nonempty (ChainHomotopy (g.comp f) (CochainMap.id C)) ∧
    Nonempty (ChainHomotopy (f.comp g) (CochainMap.id D))

/-! ## 2. Cohomology and Quasi-Isomorphisms -/

/-- Degree-$k$ cocycles $\ker(d^k)$ of a cochain complex $C^\bullet$. -/
def Cocycle {R : Type u} [Ring R] (C : CochainComplex R) (k : Int) : Type u :=
  { x : C.obj k // C.d k x = 0 }

/-- Coboundary equivalence relation on degree-$k$ cocycles: $x \sim y$ iff $x - y \in \mathrm{im}(d^{k-1})$. -/
def CohomRel {R : Type u} [Ring R] (C : CochainComplex R) (k : Int)
    (x y : Cocycle C k) : Prop :=
  ∃ (j : Int) (hj : j + 1 = k) (z : C.obj j), hj ▸ C.d j z = x.val - y.val

/-- The $k$-th cohomology $H^k(C^\bullet) = \ker(d^k) / \mathrm{im}(d^{k-1})$. -/
def Cohomology {R : Type u} [Ring R] (C : CochainComplex R) (k : Int) : Type u :=
  Quot (CohomRel C k)

/-- The map on degree-$k$ cohomology $H^k(f) : H^k(C^\bullet) \to H^k(D^\bullet)$ induced by a
cochain map $f : C^\bullet \to D^\bullet$. -/
def cohomologyMap {R : Type u} [Ring R] {C D : CochainComplex R}
    (f : CochainMap C D) (k : Int) : Cohomology C k → Cohomology D k :=
  Quot.lift
    (fun x => Quot.mk (CohomRel D k)
      ⟨f.map k x.val, by
        rw [f.comm, x.property]
        have h := f.map_add (k + 1) 0 0
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)⟩)
    (fun x y h => by
      rcases h with ⟨j, hj, z, hz⟩
      refine Quot.sound ⟨j, hj, f.map j z, ?_⟩
      subst hj
      dsimp only at hz ⊢
      rw [f.comm j z, hz]
      have h0 : f.map (j + 1) 0 = 0 := by
        have h := f.map_add (j + 1) 0 0
        rw [add_zero] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      have hneg : f.map (j + 1) (-y.val) = -f.map (j + 1) y.val := by
        have h := f.map_add (j + 1) (-y.val) y.val
        rw [neg_add_cancel, h0] at h
        exact eq_neg_of_add_eq_zero_left h.symm
      rw [sub_eq_add_neg, f.map_add, hneg, ← sub_eq_add_neg])

/-- A cochain map is a quasi-isomorphism if it induces bijections on cohomology in all degrees. -/
def IsQuasiIso {R : Type u} [Ring R] {C D : CochainComplex R} (f : CochainMap C D) : Prop :=
  ∀ k : Int, Function.Bijective (cohomologyMap f k)

/-! ## 3. Complexes of Inverse Systems, Surjective Systems, and Equivalences -/

/-- A cochain complex in the abelian category $\mathrm{Mod}(\mathbb{N}, (A_n))$ of inverse systems
of $(A_n)$-modules. -/
structure InvComplex (A : InvRingSys.{u}) where
  level : ∀ n : Nat, CochainComplex (A.ring n)
  trans : ∀ n k, (level (n + 1)).obj k → (level n).obj k
  trans_add : ∀ n k x y, trans n k (x + y) = trans n k x + trans n k y
  trans_smul : ∀ n k (a : A.ring (n + 1)) x, trans n k (a • x) = (A.map n a) • trans n k x
  trans_d : ∀ n k x, (level n).d k (trans n k x) = trans n (k + 1) ((level (n + 1)).d k x)

/-- An inverse system of complexes is surjective if every transition map $M_{n+1}^k \to M_n^k$
is surjective. -/
def InvComplex.IsSurjective {A : InvRingSys.{u}} (M : InvComplex A) : Prop :=
  ∀ n k, Function.Surjective (M.trans n k)

/-- A morphism in $\mathrm{Ch}(\mathrm{Mod}(\mathbb{N}, (A_n)))$: levelwise cochain maps commuting
strictly with all transition maps. -/
structure InvComplexMap {A : InvRingSys.{u}} (K M : InvComplex A) where
  level : ∀ n : Nat, CochainMap (K.level n) (M.level n)
  comm_trans : ∀ n k x, M.trans n k ((level (n + 1)).map k x) = (level n).map k (K.trans n k x)

/-- The identity morphism in $\mathrm{Ch}(\mathrm{Mod}(\mathbb{N}, (A_n)))$. -/
def InvComplexMap.id {A : InvRingSys.{u}} (K : InvComplex A) : InvComplexMap K K where
  level n := CochainMap.id (K.level n)
  comm_trans _ _ _ := rfl

/-- Composition of morphisms in $\mathrm{Ch}(\mathrm{Mod}(\mathbb{N}, (A_n)))$. -/
def InvComplexMap.comp {A : InvRingSys.{u}} {K M N : InvComplex A}
    (g : InvComplexMap M N) (f : InvComplexMap K M) : InvComplexMap K N where
  level n := (g.level n).comp (f.level n)
  comm_trans n k x := by
    change N.trans n k ((g.level (n + 1)).map k ((f.level (n + 1)).map k x)) =
      (g.level n).map k ((f.level n).map k (K.trans n k x))
    rw [g.comm_trans, f.comm_trans]

/-- A chain homotopy in $\mathrm{Ch}(\mathrm{Mod}(\mathbb{N}, (A_n)))$: levelwise chain homotopies
commuting strictly with the transition maps. -/
structure InvChainHomotopy {A : InvRingSys.{u}} {K M : InvComplex A}
    (f g : InvComplexMap K M) where
  level : ∀ n : Nat, ChainHomotopy (f.level n) (g.level n)
  comm_trans : ∀ n k x,
    M.trans n k ((level (n + 1)).hom k x) = (level n).hom k (K.trans n (k + 1) x)

/-- A morphism is a homotopy equivalence in $K(\mathrm{Mod}(\mathbb{N}, (A_n)))$. -/
def IsInvHomotopyEquiv {A : InvRingSys.{u}} {K M : InvComplex A}
    (f : InvComplexMap K M) : Prop :=
  ∃ g : InvComplexMap M K,
    Nonempty (InvChainHomotopy (g.comp f) (InvComplexMap.id K)) ∧
    Nonempty (InvChainHomotopy (f.comp g) (InvComplexMap.id M))

/-- A morphism is a levelwise chain homotopy equivalence (an isomorphism in
$K(\mathrm{Mod})^{\omega^{\mathrm{op}}}$). -/
def IsLevelwiseHomotopyEquiv {A : InvRingSys.{u}} {K M : InvComplex A}
    (f : InvComplexMap K M) : Prop :=
  ∀ n : Nat, IsChainHomotopyEquiv (f.level n)

/-- A morphism in $\mathrm{Ch}(\mathrm{Mod}(\mathbb{N}, (A_n)))$ is a quasi-isomorphism
(equivalently, an isomorphism in $D(\mathrm{Mod}(\mathbb{N}, (A_n)))$), since cohomology in
$\mathrm{Mod}(\mathbb{N}, (A_n))$ is computed levelwise. -/
def IsInvQuasiIso {A : InvRingSys.{u}} {K M : InvComplex A}
    (f : InvComplexMap K M) : Prop :=
  ∀ n : Nat, IsQuasiIso (f.level n)

/-! ## 4. Main Theorem -/

/-- Complete resolution of MathOverflow 487570:
1. Every cochain complex $K^\bullet$ in $\mathrm{Mod}(\mathbb{N}, (A_n))$ admits a morphism
   $\psi : K^\bullet \to M^\bullet$ in $\mathrm{Ch}(\mathrm{Mod}(\mathbb{N}, (A_n)))$ to a
   surjective inverse system $M^\bullet$ that is both a levelwise chain homotopy equivalence and a
   quasi-isomorphism (hence an isomorphism in $D(\mathrm{Mod}(\mathbb{N}, (A_n)))$).
2. Every levelwise chain homotopy equivalence in $\mathrm{Ch}(\mathrm{Mod}(\mathbb{N}, (A_n)))$ is
   automatically a quasi-isomorphism (so no lift to $K(\mathrm{Mod}(\mathbb{N}, (A_n)))$ is needed
   to obtain an isomorphism in the derived category).
3. In $K(\mathcal{A}^{\omega^{\mathrm{op}}})$ (for $A_n = \mathbb{Z}$), there exists a complex
   $K^\bullet$ that is not homotopy equivalent to any surjective inverse system, and in particular
   admits a morphism $\psi : K^\bullet \to M^\bullet$ to a surjective inverse system that is both
   a levelwise homotopy equivalence and a quasi-isomorphism, yet not an isomorphism in
   $K(\mathcal{A}^{\omega^{\mathrm{op}}})$. -/
theorem main :
    (∀ (A : InvRingSys.{u}) (K : InvComplex A),
      ∃ (M : InvComplex A) (ψ : InvComplexMap K M),
        M.IsSurjective ∧ IsLevelwiseHomotopyEquiv ψ ∧ IsInvQuasiIso ψ) ∧
    (∀ (A : InvRingSys.{u}) (K M : InvComplex A) (ψ : InvComplexMap K M),
      IsLevelwiseHomotopyEquiv ψ → IsInvQuasiIso ψ) ∧
    (∃ K : InvComplex constIntRingSys,
      (∀ (M : InvComplex constIntRingSys) (φ : InvComplexMap K M),
        M.IsSurjective → ¬ IsInvHomotopyEquiv φ) ∧
      (∃ (M : InvComplex constIntRingSys) (ψ : InvComplexMap K M),
        M.IsSurjective ∧ IsLevelwiseHomotopyEquiv ψ ∧ IsInvQuasiIso ψ ∧
        ¬ IsInvHomotopyEquiv ψ)) := by
  sorry

end OMA.S_mo_487570
