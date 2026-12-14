import Mathlib.Logic.Basic

/-!
# MathOverflow 456214: Generalization of $H^*(\Gamma; \mathbb{Z}\Gamma) \cong H^*_c(X; \mathbb{Z})$?

Let $\Gamma$ be a group acting freely and cocompactly on a cellular complex $X$, so that the
cellular chain complex $C_*(X)$ consists of finitely generated free $\mathbb{Z}\Gamma$-modules
$C_n(X) \cong (\mathbb{Z}\Gamma)^{\mathrm{rk}(n)}$.

We answer both questions of the post at the cochain/chain level and with explicit witnesses on
$\Gamma = \mathbb{Z}$ acting by translation on $X = \mathbb{R}$:
1. **Question 1 (Cochain isomorphism for induced modules $M = \mathbb{Z}\Gamma \otimes_{\mathbb{Z}} A$)**:
   for any abelian group $A$, writing $\operatorname{Ind}(\Gamma, A)$ for the finitely supported
   functions $\Gamma \to A$ with left $\Gamma$-action $(g \cdot f)(h) = f(g^{-1} h)$, the map
   $\Psi(\phi)(h, i) = \phi(i)(h^{-1})$ gives a canonical bijection
   $$\operatorname{Hom}_{\mathbb{Z}\Gamma}\!\left(C_n(X),\, \operatorname{Ind}(\Gamma, A)\right) \xrightarrow{\;\sim\;} C_c^n(X; A)$$
   preserving finite support and commuting with coboundaries ($\delta_c \circ \Psi = \Psi \circ \delta_{\mathrm{Hom}}$),
   yielding $H^*(\Gamma; \mathbb{Z}\Gamma \otimes_{\mathbb{Z}} A) \cong H_c^*(X; A)$ (in particular for
   $M = \mathbb{Z}\Lambda$ along an injective homomorphism $\varphi : \Gamma \hookrightarrow \Lambda$).
2. **Question 2 (Homological counterpart via locally finite chains and coinduced modules)**:
   writing $\operatorname{Coind}(\Gamma, A) = (\Gamma \to A)$ with right $\Gamma$-action
   $(f \cdot g)(h) = f(h g^{-1})$, the map $\Theta(f)(h, i) = f(i)(h)$ gives a canonical
   chain-level bijection
   $$\operatorname{Coind}(\Gamma, A) \otimes_{\mathbb{Z}\Gamma} C_n(X) \xrightarrow{\;\sim\;} C_n^{\mathrm{lf}}(X; A)$$
   commuting with boundaries ($\partial^{\mathrm{lf}} \circ \Theta = \Theta \circ \partial_\otimes$),
   yielding $H_*^{\mathrm{lf}}(X; A) \cong H_*(\Gamma; \operatorname{Coind}_1^\Gamma(A))$.
3. **Concrete realization on $\Gamma = \mathbb{Z}$ acting on $X = \mathbb{R}$**:
   - The naive guess $H^*(\Gamma, M) \cong H_c^*(X, M_\Gamma)$ fails for trivial $M = \mathbb{Z}$
     (where $M_\Gamma = \mathbb{Z}$): $H^0(\mathbb{Z}; \mathbb{Z}) \neq 0$, whereas every compactly
     supported $0$-cocycle in $C_c^0(\mathbb{R}; \mathbb{Z})$ vanishes identically ($H_c^0(\mathbb{R}; \mathbb{Z}) = 0$).
   - In homology, the constant $1$-chain in $C_1^{\mathrm{lf}}(\mathbb{R}; \mathbb{Z})$ is a non-zero
     locally finite $1$-cycle ($H_1^{\mathrm{lf}}(\mathbb{R}; \mathbb{Z}) \neq 0$), whereas every
     finitely supported $1$-cycle vanishes identically ($H_1(\mathbb{Z}; \mathbb{Z}[\mathbb{Z}]) = 0$),
     demonstrating that the coinduced module $\mathbb{Z}^\Gamma$ cannot be replaced by $\mathbb{Z}\Gamma$.
-/

namespace OMA.S_mo_456214

/-- A group presented by its carrier, operations, and group axioms. -/
structure GroupData where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_inv : ∀ a, mul a (inv a) = one
  inv_mul : ∀ a, mul (inv a) a = one

/-- An abelian group presented by its carrier, operations, and group axioms. -/
structure AbData where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero

/-- Natural-number scalar multiplication in an abelian group. -/
def abNsmul (A : AbData) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | k + 1, x => A.add x (abNsmul A k x)

/-- Integer scalar multiplication in an abelian group. -/
def abZsmul (A : AbData) : Int → A.Carrier → A.Carrier
  | Int.ofNat k, x => abNsmul A k x
  | Int.negSucc k, x => A.neg (abNsmul A (k + 1) x)

/-- Sum of a list of elements in an abelian group. -/
def abListSum (A : AbData) : List A.Carrier → A.Carrier
  | [] => A.zero
  | x :: xs => A.add x (abListSum A xs)

/-- Sum over `Fin m` in an abelian group. -/
def abFinSum (A : AbData) : ∀ {m : Nat}, (Fin m → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | m + 1, f => A.add (f ⟨0, Nat.zero_lt_succ m⟩) (abFinSum A (fun i => f i.succ))

/--
A cellular chain complex of finitely generated free `Z[G]`-modules coming from a free
cocompact `G`-action on a cellular complex `X`: `rk n` is the number of `G`-orbits of
`n`-cells, and `bdry n j i` is the finite list of `(g, m)` terms in the `(j, i)`-entry
of the boundary map `∂(e_j) = ∑_i (∑_{(g, m)} m · g) e_i`.
-/
structure FreeCocompactComplex (G : GroupData) where
  rk : Nat → Nat
  bdry : ∀ n, Fin (rk (n + 1)) → Fin (rk n) → List (G.Carrier × Int)

/-- Finite support predicate for a `G`-indexed family of elements in `A`. -/
def HasFinSupp (G : GroupData) (A : AbData) (f : G.Carrier → A.Carrier) : Prop :=
  ∃ S : List G.Carrier, ∀ h : G.Carrier, h ∉ S → f h = A.zero

/-- Finite support predicate for a cellular `n`-cochain `G × Fin (rk n) → A`. -/
def IsCompactlySupported {G : GroupData} (X : FreeCocompactComplex G) (A : AbData) (n : Nat)
    (Φ : G.Carrier → Fin (X.rk n) → A.Carrier) : Prop :=
  ∃ S : List G.Carrier, ∀ (h : G.Carrier) (i : Fin (X.rk n)), h ∉ S → Φ h i = A.zero

/--
`G`-equivariant cochain in `Hom_{Z[G]}(C_n(X), Ind(G, A))`, identified with its values
on the free basis `Fin (X.rk n)` into `Ind(G, A) = { f : G → A // HasFinSupp f }`.
-/
abbrev HomIndCochain {G : GroupData} (X : FreeCocompactComplex G) (A : AbData) (n : Nat) : Type :=
  Fin (X.rk n) → { f : G.Carrier → A.Carrier // HasFinSupp G A f }

/-- Left `G`-action on `G → A`: `(g · f)(h) = f(g⁻¹ h)`. -/
def indLeftAct (G : GroupData) (A : AbData) (g : G.Carrier)
    (f : G.Carrier → A.Carrier) : G.Carrier → A.Carrier :=
  fun h => f (G.mul (G.inv g) h)

/-- Coboundary on `Hom_{Z[G]}(C_*(X), Ind(G, A))` (underlying function). -/
def homIndCobdry {G : GroupData} (X : FreeCocompactComplex G) (A : AbData) (n : Nat)
    (φ : HomIndCochain X A n) (j : Fin (X.rk (n + 1))) (h : G.Carrier) : A.Carrier :=
  abFinSum A (fun i =>
    abListSum A ((X.bdry n j i).map (fun gm =>
      abZsmul A gm.2 (indLeftAct G A gm.1 (φ i).val h))))

/-- Cellular coboundary on `C^n(X; A)`: `(δ_c Φ)(h, j) = Φ(∂(h · e_j))`. -/
def cellCobdry {G : GroupData} (X : FreeCocompactComplex G) (A : AbData) (n : Nat)
    (Φ : G.Carrier → Fin (X.rk n) → A.Carrier) (h : G.Carrier) (j : Fin (X.rk (n + 1))) :
    A.Carrier :=
  abFinSum A (fun i =>
    abListSum A ((X.bdry n j i).map (fun gm =>
      abZsmul A gm.2 (Φ (G.mul h gm.1) i))))

/-- Canonical map `Ψ : Hom_{Z[G]}(C_n(X), Ind(G, A)) → C_c^n(X; A)`, `Ψ(φ)(h, i) = φ(i)(h⁻¹)`. -/
def psiMap {G : GroupData} (X : FreeCocompactComplex G) (A : AbData) (n : Nat)
    (φ : HomIndCochain X A n) : G.Carrier → Fin (X.rk n) → A.Carrier :=
  fun h i => (φ i).val (G.inv h)

/-- Right `G`-action on the coinduced module `Coind(G, A) = (G → A)`: `(f · g)(h) = f(h g⁻¹)`. -/
def coindRightAct (G : GroupData) (A : AbData) (f : G.Carrier → A.Carrier)
    (g : G.Carrier) : G.Carrier → A.Carrier :=
  fun h => f (G.mul h (G.inv g))

/-- Tensor chain `Coind(G, A) ⊗_{Z[G]} C_n(X)`, identified with `Fin (X.rk n) → (G → A)`. -/
abbrev CoindTensorChain {G : GroupData} (X : FreeCocompactComplex G) (A : AbData) (n : Nat) :
    Type :=
  Fin (X.rk n) → G.Carrier → A.Carrier

/-- Boundary map on `Coind(G, A) ⊗_{Z[G]} C_*(X)`. -/
def coindTensorBdry {G : GroupData} (X : FreeCocompactComplex G) (A : AbData) (n : Nat)
    (f : CoindTensorChain X A (n + 1)) (i : Fin (X.rk n)) (h : G.Carrier) : A.Carrier :=
  abFinSum A (fun j =>
    abListSum A ((X.bdry n j i).map (fun gm =>
      abZsmul A gm.2 (coindRightAct G A (f j) gm.1 h))))

/-- Locally finite cellular boundary on `C_*^{lf}(X; A)` (`c : G → Fin (X.rk n) → A`). -/
def lfCellBdry {G : GroupData} (X : FreeCocompactComplex G) (A : AbData) (n : Nat)
    (c : G.Carrier → Fin (X.rk (n + 1)) → A.Carrier) (h : G.Carrier) (i : Fin (X.rk n)) :
    A.Carrier :=
  abFinSum A (fun j =>
    abListSum A ((X.bdry n j i).map (fun gm =>
      abZsmul A gm.2 (c (G.mul h (G.inv gm.1)) j))))

/-- Canonical map `Θ : Coind(G, A) ⊗_{Z[G]} C_n(X) → C_n^{lf}(X; A)`, `Θ(f)(h, i) = f(i)(h)`. -/
def thetaMap {G : GroupData} (X : FreeCocompactComplex G) (A : AbData) (n : Nat)
    (f : CoindTensorChain X A n) : G.Carrier → Fin (X.rk n) → A.Carrier :=
  fun h i => f i h

/-- Coboundary on `Hom_{Z[G]}(C_*(X), A)` for a trivial `G`-module `A`. -/
def trivHomCobdry {G : GroupData} (X : FreeCocompactComplex G) (A : AbData) (n : Nat)
    (φ : Fin (X.rk n) → A.Carrier) (j : Fin (X.rk (n + 1))) : A.Carrier :=
  abFinSum A (fun i =>
    abListSum A ((X.bdry n j i).map (fun gm => abZsmul A gm.2 (φ i))))

/--
Main theorem answering MathOverflow 456214:
1. For every group `G`, abelian group `A`, and free cocompact `G`-complex `X`, `psiMap` is a
   bijection between `Hom_{Z[G]}(C_n(X), Ind(G, A))` and compactly supported cellular cochains
   `C_c^n(X; A)` that commutes with coboundaries (and `homIndCobdry` preserves finite support).
2. For every `G`, `A`, `X`, `coindRightAct` is a right `G`-action and `thetaMap` is a bijection
   between `Coind(G, A) ⊗_{Z[G]} C_n(X)` and `C_n^{lf}(X; A)` that commutes with boundaries.
3. On `G = Z` acting freely and cocompactly by translation on `X = R` (`C_1 = Z[Z] → C_0 = Z[Z]`
   via `t - 1`) with `A = Z`:
   - `H^0(Z; Z) ≠ 0` (nonzero trivial-module 0-cocycle) whereas `H_c^0(R; Z) = 0` (every
     compactly supported 0-cocycle is identically `0`), disproving `H^*(G, M) ≅ H_c^*(X, M_G)` in general;
   - `H_1^{lf}(R; Z) ≠ 0` (nonzero locally finite 1-cycle) whereas every finitely supported
     1-cycle vanishes identically (`H_1(Z; Z[Z]) = 0`), confirming the necessity of `Coind(G, Z) = Z^G`.
-/
theorem main :
    (∀ (G : GroupData) (A : AbData) (X : FreeCocompactComplex G) (n : Nat),
      (∀ φ : HomIndCochain X A n, IsCompactlySupported X A n (psiMap X A n φ)) ∧
      (∀ φ₁ φ₂ : HomIndCochain X A n,
        (∀ h i, psiMap X A n φ₁ h i = psiMap X A n φ₂ h i) →
        ∀ i h, (φ₁ i).val h = (φ₂ i).val h) ∧
      (∀ Φ : G.Carrier → Fin (X.rk n) → A.Carrier,
        IsCompactlySupported X A n Φ →
        ∃ φ : HomIndCochain X A n, ∀ h i, psiMap X A n φ h i = Φ h i) ∧
      (∀ (φ : HomIndCochain X A n) (j : Fin (X.rk (n + 1))),
        HasFinSupp G A (homIndCobdry X A n φ j)) ∧
      (∀ (φ : HomIndCochain X A n) (h : G.Carrier) (j : Fin (X.rk (n + 1))),
        cellCobdry X A n (psiMap X A n φ) h j = homIndCobdry X A n φ j (G.inv h))) ∧
    (∀ (G : GroupData) (A : AbData) (X : FreeCocompactComplex G) (n : Nat),
      (∀ (f : G.Carrier → A.Carrier) (g₁ g₂ : G.Carrier) (h : G.Carrier),
        coindRightAct G A (coindRightAct G A f g₁) g₂ h =
          coindRightAct G A f (G.mul g₁ g₂) h) ∧
      (∀ f₁ f₂ : CoindTensorChain X A n,
        (∀ h i, thetaMap X A n f₁ h i = thetaMap X A n f₂ h i) →
        ∀ i h, f₁ i h = f₂ i h) ∧
      (∀ c : G.Carrier → Fin (X.rk n) → A.Carrier,
        ∃ f : CoindTensorChain X A n, ∀ h i, thetaMap X A n f h i = c h i) ∧
      (∀ (f : CoindTensorChain X A (n + 1)) (h : G.Carrier) (i : Fin (X.rk n)),
        lfCellBdry X A n (thetaMap X A (n + 1) f) h i = coindTensorBdry X A n f i h)) ∧
    (∃ (G : GroupData) (hG : G.Carrier = Int)
       (A : AbData) (hA : A.Carrier = Int)
       (X : FreeCocompactComplex G),
      (∀ x y : G.Carrier, cast hG (G.mul x y) = cast hG x + cast hG y) ∧
      (∀ x y : A.Carrier, cast hA (A.add x y) = cast hA x + cast hA y) ∧
      X.rk 0 = 1 ∧ X.rk 1 = 1 ∧ X.rk 2 = 0 ∧
      (∃ φ : Fin (X.rk 0) → A.Carrier,
        (∀ j, trivHomCobdry X A 0 φ j = A.zero) ∧ ∃ i, φ i ≠ A.zero) ∧
      (∀ Φ : G.Carrier → Fin (X.rk 0) → A.Carrier,
        IsCompactlySupported X A 0 Φ →
        (∀ h j, cellCobdry X A 0 Φ h j = A.zero) →
        ∀ h i, Φ h i = A.zero) ∧
      (∃ c : G.Carrier → Fin (X.rk 1) → A.Carrier,
        (∀ h i, lfCellBdry X A 0 c h i = A.zero) ∧ ∃ h j, c h j ≠ A.zero) ∧
      (∀ c : G.Carrier → Fin (X.rk 1) → A.Carrier,
        IsCompactlySupported X A 1 c →
        (∀ h i, lfCellBdry X A 0 c h i = A.zero) →
        ∀ h j, c h j = A.zero)) := by
  sorry

end OMA.S_mo_456214
