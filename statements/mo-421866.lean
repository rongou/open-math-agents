import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Rat.Cast.Order

/-!
# Galois invariants of p-adic Tate modules and G-stable subspaces

For an abelian variety A over a finite extension K / ℚ_p, Bloch-Kato
(Cor. 3.8.4, Ex. 3.10.1-3.10.2) implies H^0(K, V_p(A)) = 0, which appears to
conflict with Serre's theorem (A.2.4) that a CM elliptic curve has a nontrivial
G_K-stable subspace in V_p(E). There is no contradiction:
1. H^0(K, V_p(A)) = 0 is genuinely true: the integral Tate module T_p(A) is
   p-torsion-free, and whenever A^G[p^∞] has bounded exponent (as holds for
   A(K)[p^∞] by finiteness of torsion in a p-adic Lie group), both
   H^0(G, T_p(A)) = 0 and H^0(G, V_p(A)) = 0.
2. Conversely, if A^G contains a nonzero p-divisible p-power torsion sequence,
   then both H^0(G, T_p(A)) and H^0(G, V_p(A)) are nonzero.
3. A G-stable (invariant) subspace W ≤ V (g • W ⊆ W) is strictly weaker than
   a G-fixed (invariant) vector v ∈ H^0(G, V) = V^G (g • v = v): on any
   G-stable subspace where G acts via a nontrivial character χ : G → k^×,
   we have W ⊓ H^0(G, V) = ⊥.
4. If V = W_1 ⊕ W_2 splits into G-stable subspaces with nontrivial characters
   (as for a CM elliptic curve), then H^0(G, V) = ⊥ even though W_1, W_2 are
   proper nontrivial G-stable subspaces; we exhibit a concrete 2-dimensional
   witness over ℚ.
-/

namespace OMA.S_mo_421866

/-- Integral p-adic Tate module T_p(A) = lim_← A[p^n] of an abelian group A. -/
structure TateModule (p : Nat) (A : Type) [AddCommGroup A] where
  seq : Nat → A
  torsion : ∀ n : Nat, (p ^ n) • seq n = 0
  compat : ∀ n : Nat, p • seq (n + 1) = seq n

/-- Zero element of T_p(A). -/
def tateZero (p : Nat) (A : Type) [AddCommGroup A] : TateModule p A where
  seq _ := 0
  torsion n := smul_zero (p ^ n)
  compat _ := smul_zero p

/-- Natural scalar multiplication by a natural number on T_p(A). -/
def tateNSmul {p : Nat} {A : Type} [AddCommGroup A] (m : Nat) (x : TateModule p A) :
    TateModule p A where
  seq n := m • x.seq n
  torsion n := by
    rw [smul_comm, x.torsion n, smul_zero]
  compat n := by
    rw [smul_comm, x.compat n]

/-- Induced Galois action of G on T_p(A) from a group action by automorphisms on A. -/
def tateGSmul {G : Type} [Group G] {p : Nat} {A : Type} [AddCommGroup A]
    [DistribMulAction G A] (g : G) (x : TateModule p A) : TateModule p A where
  seq n := g • x.seq n
  torsion n := by
    rw [← smul_comm, x.torsion n, smul_zero]
  compat n := by
    rw [← smul_comm, x.compat n]

/-- Boundedness of the exponent of G-invariant p-power torsion A^G[p^∞]. -/
def HasBoundedFixedPTorsion (G : Type) [Group G] (p : Nat) (A : Type)
    [AddCommGroup A] [DistribMulAction G A] : Prop :=
  ∃ m : Nat, ∀ a : A, (∀ g : G, g • a = a) → (∃ n : Nat, (p ^ n) • a = 0) → (p ^ m) • a = 0

/-- Equivalence relation defining V_p(A) = T_p(A)[1/p] on pairs (x, k) representing x / p^k. -/
def ratTateEquiv {p : Nat} {A : Type} [AddCommGroup A]
    (u v : TateModule p A × Nat) : Prop :=
  ∀ n : Nat, (p ^ v.2) • u.1.seq n = (p ^ u.2) • v.1.seq n

/-- Galois-invariance of a rational Tate element [x / p^k] ∈ V_p(A). -/
def IsRatTateFixed (G : Type) [Group G] {p : Nat} {A : Type} [AddCommGroup A]
    [DistribMulAction G A] (v : TateModule p A × Nat) : Prop :=
  ∀ g : G, ratTateEquiv (tateGSmul g v.1, v.2) v

/-- The Galois-fixed submodule H^0(G, V) = V^G of a k-linear G-representation V. -/
def GaloisFixed (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] [SMulCommClass G k V] : Submodule k V where
  carrier := { v : V | ∀ g : G, g • v = v }
  zero_mem' g := smul_zero g
  add_mem' {x y} hx hy g := by
    rw [smul_add, hx g, hy g]
  smul_mem' c {x} hx g := by
    rw [smul_comm, hx g]

/-- A submodule W ≤ V is G-stable (invariant) if g • w ∈ W for all g ∈ G and w ∈ W. -/
def IsGaloisStable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] (W : Submodule k V) : Prop :=
  ∀ (g : G) (w : V), w ∈ W → g • w ∈ W

/-- G acts on a submodule W ≤ V via a character χ : G → k^×. -/
def ActsByCharacter {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] (W : Submodule k V) (χ : G → kˣ) : Prop :=
  ∀ (g : G) (w : V), w ∈ W → g • w = (χ g : k) • w

/-- Resolution of the Bloch-Kato vs. Serre CM paradox for Galois invariants of Tate modules. -/
theorem main :
    (∀ (p : Nat) (A : Type) [AddCommGroup A] (x : TateModule p A),
      tateNSmul p x = tateZero p A → x = tateZero p A) ∧
    (∀ (G : Type) [Group G] (p : Nat) (A : Type) [AddCommGroup A] [DistribMulAction G A],
      HasBoundedFixedPTorsion G p A →
      (∀ x : TateModule p A, (∀ g : G, tateGSmul g x = x) → x = tateZero p A) ∧
      (∀ v : TateModule p A × Nat, IsRatTateFixed G v → ratTateEquiv v (tateZero p A, 0))) ∧
    (∀ (G : Type) [Group G] (p : Nat) (A : Type) [AddCommGroup A] [DistribMulAction G A],
      (∃ x : TateModule p A, x ≠ tateZero p A ∧ ∀ g : G, tateGSmul g x = x) →
      ∃ v : TateModule p A × Nat, IsRatTateFixed G v ∧ ¬ ratTateEquiv v (tateZero p A, 0)) ∧
    (∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
        [DistribMulAction G V] [SMulCommClass G k V],
      IsGaloisStable (G := G) (GaloisFixed k G V) ∧
      (∀ (W : Submodule k V) (χ : G → kˣ),
        ActsByCharacter W χ → (∃ g : G, χ g ≠ 1) → W ⊓ GaloisFixed k G V = ⊥) ∧
      (∀ (W₁ W₂ : Submodule k V) (χ₁ χ₂ : G → kˣ),
        W₁ ⊔ W₂ = ⊤ → W₁ ⊓ W₂ = ⊥ →
        ActsByCharacter W₁ χ₁ → ActsByCharacter W₂ χ₂ →
        (∃ g : G, χ₁ g ≠ 1) → (∃ g : G, χ₂ g ≠ 1) →
        GaloisFixed k G V = ⊥)) ∧
    (∃ (G : Type) (_ : Group G) (V : Type) (_ : AddCommGroup V) (_ : Module Rat V)
        (_ : DistribMulAction G V) (_ : SMulCommClass G Rat V)
        (W₁ W₂ : Submodule Rat V),
      IsGaloisStable (G := G) W₁ ∧ IsGaloisStable (G := G) W₂ ∧
      W₁ ≠ ⊥ ∧ W₁ ≠ ⊤ ∧ W₂ ≠ ⊥ ∧ W₂ ≠ ⊤ ∧
      W₁ ⊔ W₂ = ⊤ ∧ W₁ ⊓ W₂ = ⊥ ∧
      GaloisFixed Rat G V = ⊥) := by
  sorry

end OMA.S_mo_421866
