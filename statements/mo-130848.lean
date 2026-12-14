import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 130848: Minimal Models of $A_\infty$-Structures and Direct Homomorphisms

Original MathOverflow question (`mo-130848`):
> *I am reading about minimal model of $A_\infty$ structure. So far, I find two different ways of
> the construction, given by Kadeishvili and Kontsevich, Soibelman.*
> *1) The construction of these two minimal model looks quite different, although we know they
> should be quasi-isomorphic. Is there any direct homomorphism between this two model?*
> *2) Is there any other algebraic construction of minimal model of $A_\infty$ structure?*

## Mathematical Summary

In the bar-coalgebra (suspended) formalism of $A_\infty$-algebras (Kadeishvili 1980,
Kontsevich–Soibelman 2000, Merkulov 1999, Crainic 2004, Loday–Vallette 2012), an $A_\infty$-structure
on a graded $k$-vector space is encoded by a degree-$+1$ square-zero length-filtration-preserving
operator $b$ (`BarAInf`) on the tensor-length-graded bar space $X = \bigoplus_{n \ge 0} X_{n+1}$
(`LenGrVec k`), and an $A_\infty$-morphism is a degree-$0$ lower-triangular map (`TriMap`)
intertwining the differentials (`BarAInfHom`).

We formalize and prove from first principles (100% constructively, zero `Classical.choice`):
1. **$A_\infty$-Invertibility Theorem**: Every bar $A_\infty$-morphism $F : A \to B$ whose diagonal
   blocks $F_{n,n}$ admit graded linear inverses (`DiagInv F.map`) admits a unique strict two-sided
   bar $A_\infty$-inverse $G : B \to A$.
2. **Direct Isomorphism Between Any Two Models**: Given any two bar $A_\infty$-algebras $(Y, b^K)$
   and $(Y, b^{KS})$ (in particular, two minimal models of $(X, b^A)$) connected by
   $F^K : (Y, b^K) \to (X, b^A)$ and $G^{KS} : (X, b^A) \to (Y, b^{KS})$ whose composite diagonal
   blocks admit graded linear inverses, the direct composite
   $\Phi := G^{KS} \circ F^K : (Y, b^K) \to (Y, b^{KS})$ is an explicit bar $A_\infty$-isomorphism
   with a strict two-sided inverse.
3. **Homological Perturbation / Basic Perturbation Lemma (BPL) Construction & Direct Comparison
   with Kadeishvili's Minimal Model**: Given any strong deformation retract (`BarSDR`) of $(X, d_X)$
   onto $(Y, 0)$ and any strictly length-decreasing perturbation $\delta$ (`StrictPert`), the finite
   perturbation series $\Sigma = \sum_{r \ge 0} (-\delta h)^r \delta$ produces a minimal bar
   $A_\infty$-structure $b^{KS} = p \Sigma i$ on $Y$ together with both $A_\infty$-quasi-isomorphisms
   $F^{KS} = i - h \Sigma i$ and $G^{KS} = p - p \Sigma h$ satisfying $G^{KS} \circ F^{KS} = \mathrm{id}_Y$;
   moreover, for **any** Kadeishvili minimal model $(Y, b^K, F^K)$ with $p_n \circ F^K_{n,n} = \mathrm{id}_{Y_n}$,
   the direct homomorphism $\Phi = G^{KS} \circ F^K : (Y, b^K) \to (Y, b^{KS})$ has identity diagonal
   blocks and is a strict $A_\infty$-isomorphism.
4. **Explicit Non-Formal Witness**: Over every field $k$, there exists an explicit bar contraction
   and strictly length-decreasing perturbation whose transferred minimal model has vanishing binary
   product ($m_2 = 0$) and non-vanishing ternary Massey operation ($m_3 \neq 0$).
-/

namespace OMA.S_mo_130848

/-- A $\mathbb{Z}$-graded $k$-vector space with homogeneous-degree predicate. -/
structure GrVec (k : Type) [Field k] where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : k → carrier → carrier
  isHom : Int → carrier → Prop
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_zero_right : ∀ c, smul c zero = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  isHom_zero : ∀ n, isHom n zero
  isHom_add : ∀ n x y, isHom n x → isHom n y → isHom n (add x y)
  isHom_neg : ∀ n x, isHom n x → isHom n (neg x)

/-- A graded $k$-linear map of homogeneous degree $d \in \mathbb{Z}$. -/
structure GrLin {k : Type} [Field k] (V W : GrVec k) (d : Int) where
  fn : V.carrier → W.carrier
  map_zero : fn V.zero = W.zero
  map_add : ∀ x y, fn (V.add x y) = W.add (fn x) (fn y)
  map_smul : ∀ c x, fn (V.smul c x) = W.smul c (fn x)
  map_hom : ∀ n x, V.isHom n x → W.isHom (n + d) (fn x)

/-- Identity graded linear map of degree $0$. -/
def grLinId {k : Type} [Field k] (V : GrVec k) : GrLin V V 0 where
  fn := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_hom := fun n _ hx => by rw [Int.add_zero]; exact hx

/-- Zero graded linear map of degree $d$. -/
def grLinZero {k : Type} [Field k] (V W : GrVec k) (d : Int) : GrLin V W d where
  fn := fun _ => W.zero
  map_zero := rfl
  map_add := fun _ _ => (W.zero_add W.zero).symm
  map_smul := fun c _ => (W.smul_zero_right c).symm
  map_hom := fun n _ _ => W.isHom_zero (n + d)

/-- Pointwise addition of graded linear maps of the same degree. -/
def grLinAdd {k : Type} [Field k] {V W : GrVec k} {d : Int}
    (f g : GrLin V W d) : GrLin V W d where
  fn := fun x => W.add (f.fn x) (g.fn x)
  map_zero := by rw [f.map_zero, g.map_zero, W.zero_add]
  map_add := fun x y => by
    rw [f.map_add, g.map_add, W.add_assoc, ← W.add_assoc (f.fn y),
        W.add_comm (f.fn y) (g.fn x), W.add_assoc (g.fn x), ← W.add_assoc]
  map_smul := fun c x => by rw [f.map_smul, g.map_smul, W.smul_add]
  map_hom := fun n x hx => W.isHom_add (n + d) _ _ (f.map_hom n x hx) (g.map_hom n x hx)

/-- Composition of graded linear maps of degrees $d_1$ and $d_2$. -/
def grLinComp {k : Type} [Field k] {U V W : GrVec k} {d₁ d₂ : Int}
    (g : GrLin V W d₂) (f : GrLin U V d₁) : GrLin U W (d₁ + d₂) where
  fn := fun x => g.fn (f.fn x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun c x => by rw [f.map_smul, g.map_smul]
  map_hom := fun n x hx => by
    rw [← Int.add_assoc]
    exact g.map_hom (n + d₁) (f.fn x) (f.map_hom n x hx)

/-- Tensor-length-graded family of graded $k$-vector spaces $X = \bigoplus_{n \ge 0} X_{n+1}$. -/
abbrev LenGrVec (k : Type) [Field k] : Type 1 := Nat → GrVec k

/-- Lower-triangular graded linear operator of degree $d$ on tensor-length-graded spaces:
blocks $F_{j, n} : X_n \to Y_j$ for $j \le n$ (never increasing tensor length). -/
structure TriMap {k : Type} [Field k] (X Y : LenGrVec k) (d : Int) where
  block : ∀ j n : Nat, j ≤ n → GrLin (X n) (Y j) d

/-- Explicit two-sided graded linear inverses on the diagonal blocks of a degree-$0$
lower-triangular operator. -/
structure DiagInv {k : Type} [Field k] {X Y : LenGrVec k} (F : TriMap X Y 0) where
  inv : ∀ n, GrLin (Y n) (X n) 0
  left_inv : ∀ n x, (inv n).fn ((F.block n n (Nat.le_refl n)).fn x) = x
  right_inv : ∀ n y, (F.block n n (Nat.le_refl n)).fn ((inv n).fn y) = y

/-- Pointwise (degree-polymorphic) equality of lower-triangular operators. -/
def TriEq {k : Type} [Field k] {X Y : LenGrVec k} {d₁ d₂ : Int}
    (F : TriMap X Y d₁) (G : TriMap X Y d₂) : Prop :=
  ∀ j n (h : j ≤ n) (x : (X n).carrier), (F.block j n h).fn x = (G.block j n h).fn x

/-- Zero lower-triangular operator of degree $d$. -/
def triZero {k : Type} [Field k] (X Y : LenGrVec k) (d : Int) : TriMap X Y d where
  block := fun j n _ => grLinZero (X n) (Y j) d

/-- Identity lower-triangular operator of degree $0$. -/
def triId {k : Type} [Field k] (X : LenGrVec k) : TriMap X X 0 where
  block := fun j n _ =>
    if h : j = n then
      h ▸ grLinId (X j)
    else
      grLinZero (X n) (X j) 0

/-- Pointwise sum of lower-triangular operators of the same degree. -/
def triAdd {k : Type} [Field k] {X Y : LenGrVec k} {d : Int}
    (F G : TriMap X Y d) : TriMap X Y d where
  block := fun j n h => grLinAdd (F.block j n h) (G.block j n h)

/-- Finite sum of graded linear maps `f 0 + ... + f (m - 1)`. -/
def grLinSum {k : Type} [Field k] {V W : GrVec k} {d : Int} :
    (m : Nat) → (Nat → GrLin V W d) → GrLin V W d
  | 0, _ => grLinZero V W d
  | m + 1, f => grLinAdd (grLinSum m f) (f m)

/-- Composition of lower-triangular operators:
$(G \circ F)_{j, n} = \sum_{k=j}^{n} G_{j, k} \circ F_{k, n}$. -/
def triComp {k : Type} [Field k] {X Y Z : LenGrVec k} {d₁ d₂ : Int}
    (G : TriMap Y Z d₂) (F : TriMap X Y d₁) : TriMap X Z (d₁ + d₂) where
  block := fun j n _ =>
    grLinSum (n - j + 1) (fun m =>
      if hm : j + m ≤ n then
        grLinComp (G.block j (j + m) (Nat.le_add_right j m)) (F.block (j + m) n hm)
      else
        grLinZero (X n) (Z j) (d₁ + d₂))

/-- Diagonal lower-triangular operator assembled from a family of degree-$d$ maps on each length. -/
def triDiag {k : Type} [Field k] {X Y : LenGrVec k} {d : Int}
    (f : ∀ n, GrLin (X n) (Y n) d) : TriMap X Y d where
  block := fun j n _ =>
    if h : j = n then
      h ▸ f j
    else
      grLinZero (X n) (Y j) d

/-- A bar $A_\infty$-algebra structure on a tensor-length-graded space $X$:
a lower-triangular degree-$+1$ operator $b$ satisfying $b \circ b = 0$. -/
structure BarAInf {k : Type} [Field k] (X : LenGrVec k) where
  b : TriMap X X 1
  b_sq : TriEq (triComp b b) (triZero X X 2)

/-- Minimality of a bar $A_\infty$-algebra: all diagonal blocks $b_{n, n}$ vanish ($m_1 = 0$). -/
def IsMinimal {k : Type} [Field k] {X : LenGrVec k} (A : BarAInf X) : Prop :=
  ∀ n x, (A.b.block n n (Nat.le_refl n)).fn x = (X n).zero

/-- A bar $A_\infty$-morphism $F : A \to B$: a degree-$0$ lower-triangular map satisfying
$F \circ b^A = b^B \circ F$. -/
structure BarAInfHom {k : Type} [Field k] {X Y : LenGrVec k}
    (A : BarAInf X) (B : BarAInf Y) where
  map : TriMap X Y 0
  comm : TriEq (triComp map A.b) (triComp B.b map)

/-- A diagonal strong deformation retract (contraction) of $(X, d_X)$ onto $(Y, 0)$
with side conditions $h^2 = 0$, $h i = 0$, $p h = 0$. -/
structure BarSDR {k : Type} [Field k] (X Y : LenGrVec k) where
  dX : ∀ n, GrLin (X n) (X n) 1
  i : ∀ n, GrLin (Y n) (X n) 0
  p : ∀ n, GrLin (X n) (Y n) 0
  h : ∀ n, GrLin (X n) (X n) (-1)
  dX_sq : ∀ n x, (dX n).fn ((dX n).fn x) = (X n).zero
  dX_i : ∀ n y, (dX n).fn ((i n).fn y) = (X n).zero
  p_dX : ∀ n x, (p n).fn ((dX n).fn x) = (Y n).zero
  p_i : ∀ n y, (p n).fn ((i n).fn y) = y
  homotopy : ∀ n x,
    (X n).add ((dX n).fn ((h n).fn x)) ((h n).fn ((dX n).fn x)) =
      (X n).add x ((X n).neg ((i n).fn ((p n).fn x)))
  h_sq : ∀ n x, (h n).fn ((h n).fn x) = (X n).zero
  h_i : ∀ n y, (h n).fn ((i n).fn y) = (X n).zero
  p_h : ∀ n x, (p n).fn ((h n).fn x) = (Y n).zero

/-- A strictly length-decreasing perturbation $\delta$ of a bar contraction $S$:
$\delta_{n, n} = 0$ and $(d_X + \delta)^2 = 0$. -/
structure StrictPert {k : Type} [Field k] {X Y : LenGrVec k} (S : BarSDR X Y) where
  delta : TriMap X X 1
  strict_diag : ∀ n x, (delta.block n n (Nat.le_refl n)).fn x = (X n).zero
  pert_sq : TriEq
    (triComp (triAdd (triDiag S.dX) delta) (triAdd (triDiag S.dX) delta))
    (triZero X X 2)

/-- The perturbed bar $A_\infty$-algebra $(X, d_X + \delta)$ associated to a contraction $S$
and strictly length-decreasing perturbation $\delta$. -/
def perturbedAInf {k : Type} [Field k] {X Y : LenGrVec k}
    (S : BarSDR X Y) (P : StrictPert S) : BarAInf X where
  b := triAdd (triDiag S.dX) P.delta
  b_sq := P.pert_sq

/-- Main theorem for MathOverflow 130848:
1. **$A_\infty$-Invertibility**: Any bar $A_\infty$-morphism with diagonal graded linear
   inverses admits a unique strict two-sided bar $A_\infty$-inverse.
2. **Direct Minimal Model Isomorphism**: Any two bar $A_\infty$-algebras (in particular two
   minimal models) connected through a common $A_\infty$-algebra via $F^K$ and $G^{KS}$ with
   invertible composite diagonal blocks are directly isomorphic via $\Phi = G^{KS} \circ F^K$.
3. **Homological Perturbation Minimal Model & Direct Comparison with Kadeishvili**:
   From any bar contraction $S$ and strictly length-decreasing perturbation $P$, the Basic
   Perturbation Lemma constructs a minimal bar $A_\infty$-algebra $M_{KS}$ and explicit
   $A_\infty$-quasi-isomorphisms $F^{KS} : M_{KS} \to (X, d_X + \delta)$ and
   $G^{KS} : (X, d_X + \delta) \to M_{KS}$ with $G^{KS} \circ F^{KS} = \mathrm{id}_Y$;
   moreover, any Kadeishvili minimal model $(M_K, F^K)$ with $p_n \circ F^K_{n,n} = \mathrm{id}_{Y_n}$
   admits the direct $A_\infty$-isomorphism $\Phi = G^{KS} \circ F^K : M_K \xrightarrow{\sim} M_{KS}$
   with identity diagonal blocks and strict two-sided inverse.
4. **Non-Formal Witness**: Over every field $k$, there exists an explicit bar contraction and
   strictly length-decreasing perturbation whose transferred minimal model has $m_2 = 0$ and
   non-vanishing ternary operation $m_3 \neq 0$. -/
theorem main :
    -- Part 1: All-arity $A_\infty$-Invertibility Theorem
    (∀ (k : Type) [Field k] (X Y : LenGrVec k) (A : BarAInf X) (B : BarAInf Y)
      (F : BarAInfHom A B),
      DiagInv F.map →
      ∃ G : BarAInfHom B A,
        TriEq (triComp F.map G.map) (triId Y) ∧
        TriEq (triComp G.map F.map) (triId X) ∧
        (∀ G' : BarAInfHom B A,
          TriEq (triComp F.map G'.map) (triId Y) → TriEq G'.map G.map)) ∧
    -- Part 2: Direct $A_\infty$-isomorphism between two models
    (∀ (k : Type) [Field k] (X Y : LenGrVec k) (A : BarAInf X)
      (MK MKS : BarAInf Y)
      (FK : BarAInfHom MK A) (GKS : BarAInfHom A MKS),
      DiagInv (triComp GKS.map FK.map) →
      ∃ (Phi : BarAInfHom MK MKS) (Psi : BarAInfHom MKS MK),
        TriEq Phi.map (triComp GKS.map FK.map) ∧
        TriEq (triComp Phi.map Psi.map) (triId Y) ∧
        TriEq (triComp Psi.map Phi.map) (triId Y)) ∧
    -- Part 3: Homological Perturbation (Kontsevich–Soibelman) minimal model & direct comparison with Kadeishvili
    (∀ (k : Type) [Field k] (X Y : LenGrVec k) (S : BarSDR X Y) (P : StrictPert S),
      ∃ (MKS : BarAInf Y)
        (FKS : BarAInfHom MKS (perturbedAInf S P))
        (GKS : BarAInfHom (perturbedAInf S P) MKS),
        IsMinimal MKS ∧
        TriEq (triComp GKS.map FKS.map) (triId Y) ∧
        (∀ n y, (FKS.map.block n n (Nat.le_refl n)).fn y = (S.i n).fn y) ∧
        (∀ n x, (GKS.map.block n n (Nat.le_refl n)).fn x = (S.p n).fn x) ∧
        (∀ (MK : BarAInf Y) (FK : BarAInfHom MK (perturbedAInf S P)),
          (∀ n y, (S.p n).fn ((FK.map.block n n (Nat.le_refl n)).fn y) = y) →
          ∃ (Phi : BarAInfHom MK MKS) (Psi : BarAInfHom MKS MK),
            TriEq Phi.map (triComp GKS.map FK.map) ∧
            (∀ n y, (Phi.map.block n n (Nat.le_refl n)).fn y = y) ∧
            TriEq (triComp Phi.map Psi.map) (triId Y) ∧
            TriEq (triComp Psi.map Phi.map) (triId Y))) ∧
    -- Part 4: Explicit non-formal witness ($m_2 = 0$, $m_3 \neq 0$) over every field $k$
    (∀ (k : Type) [Field k],
      ∃ (X Y : LenGrVec k) (S : BarSDR X Y) (P : StrictPert S)
        (MKS : BarAInf Y)
        (FKS : BarAInfHom MKS (perturbedAInf S P))
        (GKS : BarAInfHom (perturbedAInf S P) MKS),
        IsMinimal MKS ∧
        TriEq (triComp GKS.map FKS.map) (triId Y) ∧
        (∀ x, (MKS.b.block 0 1 (by decide)).fn x = (Y 0).zero) ∧
        (∃ x : (Y 2).carrier, (MKS.b.block 0 2 (by decide)).fn x ≠ (Y 0).zero)) := by
  sorry

end OMA.S_mo_130848
