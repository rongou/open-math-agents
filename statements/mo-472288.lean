import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Galois Ascent: When Is a Variety or Morphism a Weil Restriction? (MathOverflow 472288)

Formalization of the algebraic and differential criteria for Galois ascent along a
finite Galois extension $L / K$ with Galois group $G$:

1. **Galois Ascent for Varieties (Functors of Points & Galois Descent)**:
   Given a finite Galois group $G$ acting on $L / K$ and an $L$-functor $Y$, the
   conjugate-product functor $\mathrm{GalProd}(Y)(T) = \prod_{\sigma \in G} Y(T^\sigma)$
   carries a canonical $G$-descent action whose $G$-invariants on any $G$-equivariant
   base change $R_L$ are canonically in bijection with $Y(R_L)$ (Weil restriction).
2. **Galois Ascent for Morphisms**:
   A $G$-equivariant morphism $F : \mathrm{GalProd}(Y_1) \to \mathrm{GalProd}(Y_2)$
   is the base change of $\mathrm{Res}_{L/K}(g)$ for an $L$-morphism $g : Y_1 \to Y_2$
   if and only if its $\mathrm{id}$-component $\mathrm{pr}_1 \circ F$ factors through
   $\mathrm{pr}_1 : \mathrm{GalProd}(Y_1) \to Y_1$. When $Y_1$ is pointed, $g$ is unique.
3. **Coordinate-Free & Matrix Cauchy–Riemann Equivalence in Characteristic $0$**:
   For a finite Galois extension $L / K$ of degree $d$ in characteristic $0$ with $K$-basis
   $(\beta_0, \dots, \beta_{d-1})$ ($\beta_0 = 1$), multiplication matrices $B_j \in M_d(K)$,
   and invertible Galois character matrix $(\sigma(\beta_j))$, a polynomial map
   $P = (P_0, \dots, P_{d-1}) \in K[X_0, \dots, X_{d-1}]^d$ satisfies the equivalence of:
   - (a) Galois ascent: $\exists! Q \in L[T], \; \sum_i \beta_i P_i(X) = Q(\sum_j \beta_j X_j)$;
   - (b) Coordinate-free $L$-linearity of differentials: $\exists D \in L[X], \; \forall j, \; \partial_j F_P = \beta_j D$;
   - (c) Basis matrix Cauchy–Riemann equations: $\forall j, i, \; \partial_j P_i = \sum_k (B_j)_{i, k} \partial_0 P_k$;
   - (d) Galois-coordinate vanishing: $\forall \sigma \neq 1, \; \partial_\sigma (\Psi^{-1} F_P) = 0$.
4. **Characteristic-$2$ Separation ($\mathbb{F}_4 / \mathbb{F}_2$)**:
   Over $\mathbb{F}_4 / \mathbb{F}_2$, the formal polynomial map $(P_0, P_1) = (X_0^2, X_1^2)$
   satisfies all formal Cauchy–Riemann equations ($\partial_j P_i = 0$) yet does not arise
   from any polynomial $Q \in \mathbb{F}_4[T]$, showing that characteristic $0$ is essential
   for the purely differential converse.
-/

namespace OMA.S_mo_472288

/-- An $L$-algebra packaged as a commutative ring equipped with a structure ring homomorphism
from $L$. -/
structure LAlg (L : Type) [CommRing L] where
  carrier : Type
  ring : CommRing carrier
  struct : L →+* carrier

/-- Morphism of $L$-algebras (commuting with the structure maps from $L$). -/
structure LAlgHom {L : Type} [CommRing L] (T₁ T₂ : LAlg L) where
  toFun : T₁.carrier → T₂.carrier
  map_one : toFun (letI := T₁.ring; 1) = (letI := T₂.ring; 1)
  map_mul : ∀ x y, toFun (letI := T₁.ring; x * y) = (letI := T₂.ring; toFun x * toFun y)
  map_zero : toFun (letI := T₁.ring; 0) = (letI := T₂.ring; 0)
  map_add : ∀ x y, toFun (letI := T₁.ring; x + y) = (letI := T₂.ring; toFun x + toFun y)
  commutes : ∀ l, toFun (T₁.struct l) = T₂.struct l

/-- A finite group $G$ acting on $L$ by $K$-algebra automorphisms. -/
structure GaloisAction (K L G : Type) [CommRing K] [CommRing L] [Algebra K L] [Group G] where
  act : G → (L ≃ₐ[K] L)
  act_one : ∀ l, act 1 l = l
  act_mul : ∀ σ τ l, act (σ * τ) l = act σ (act τ l)

/-- Twist an $L$-algebra $T$ by $\sigma \in G$: the structure map is precomposed with $\sigma$. -/
def twistLAlg {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (σ : G) (T : LAlg L) : LAlg L where
  carrier := T.carrier
  ring := T.ring
  struct := T.struct.comp (gal.act σ).toRingHom

/-- An $L$-functor of points assigns a type $Y(T)$ to each $L$-algebra $T$, functorially in
$L$-algebra homomorphisms. -/
structure LFunctor (L : Type) [CommRing L] where
  obj : LAlg L → Type
  map : ∀ {T₁ T₂ : LAlg L}, LAlgHom T₁ T₂ → obj T₁ → obj T₂
  map_id : ∀ (T : LAlg L) (x : obj T),
    map ⟨id, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩ x = x
  map_comp : ∀ {T₁ T₂ T₃ : LAlg L} (f : LAlgHom T₁ T₂) (g : LAlgHom T₂ T₃) (x : obj T₁),
    map ⟨g.toFun ∘ f.toFun,
      (congrArg g.toFun f.map_one).trans g.map_one,
      fun a b => (congrArg g.toFun (f.map_mul a b)).trans (g.map_mul (f.toFun a) (f.toFun b)),
      (congrArg g.toFun f.map_zero).trans g.map_zero,
      fun a b => (congrArg g.toFun (f.map_add a b)).trans (g.map_add (f.toFun a) (f.toFun b)),
      fun l => (congrArg g.toFun (f.commutes l)).trans (g.commutes l)⟩ x =
    map g (map f x)

/-- Galois-conjugate product functor $(\mathrm{GalProd}\,Y)(T) = \prod_{\sigma \in G} Y(T^\sigma)$. -/
def GalProd {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (Y : LFunctor L) (T : LAlg L) : Type :=
  ∀ σ : G, Y.obj (twistLAlg gal σ T)

/-- A semilinear $G$-action on an $L$-algebra $R_L$ (modeling the base change $R \otimes_K L$). -/
structure SemilinearGAlg {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) where
  alg : LAlg L
  gmap : ∀ τ : G, LAlgHom alg (twistLAlg gal τ alg)
  gmap_one : ∀ x, (gmap 1).toFun x = x
  gmap_mul : ∀ σ τ x, (gmap (σ * τ)).toFun x = (gmap σ).toFun ((gmap τ).toFun x)

/-- Canonical $L$-algebra isomorphism $(T^\tau)^{\tau^{-1}\sigma} \to T^\sigma$. -/
def twistInvMulHom {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (τ σ : G) (T : LAlg L) :
    LAlgHom (twistLAlg gal (τ⁻¹ * σ) (twistLAlg gal τ T)) (twistLAlg gal σ T) where
  toFun := id
  map_one := rfl
  map_mul _ _ := rfl
  map_zero := rfl
  map_add _ _ := rfl
  commutes l := congrArg T.struct ((gal.act_mul τ (τ⁻¹ * σ) l).symm.trans
    (congrArg (fun g => gal.act g l) (mul_inv_cancel_left τ σ)))

/-- Canonical $L$-algebra isomorphism $T^1 \to T$. -/
def twistOneHom {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (T : LAlg L) :
    LAlgHom (twistLAlg gal 1 T) T where
  toFun := id
  map_one := rfl
  map_mul _ _ := rfl
  map_zero := rfl
  map_add _ _ := rfl
  commutes l := congrArg T.struct (gal.act_one l)

/-- Regular permutation $G$-descent action on $\mathrm{GalProd}\,Y$: shifts a family on $T^\tau$
to a family on $T$. -/
def galProdShift {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (Y : LFunctor L) (τ : G) (T : LAlg L)
    (x : GalProd gal Y (twistLAlg gal τ T)) : GalProd gal Y T :=
  fun σ => Y.map (twistInvMulHom gal τ σ T) (x (τ⁻¹ * σ))

/-- Pullback of a semilinear $G$-action on $R_L$ to a $G$-action on $\mathrm{GalProd}\,Y\,(R_L)$. -/
def galProdDiagAct {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (Y : LFunctor L) (R : SemilinearGAlg gal) (τ : G)
    (x : GalProd gal Y R.alg) : GalProd gal Y R.alg :=
  galProdShift gal Y τ R.alg (fun σ =>
    Y.map (T₁ := twistLAlg gal σ R.alg) (T₂ := twistLAlg gal σ (twistLAlg gal τ R.alg))
      ⟨(R.gmap τ).toFun, (R.gmap τ).map_one, (R.gmap τ).map_mul,
        (R.gmap τ).map_zero, (R.gmap τ).map_add,
        fun l => (R.gmap τ).commutes (gal.act σ l)⟩ (x σ))

/-- A $G$-equivariant morphism $F : \mathrm{GalProd}(Y_1) \to \mathrm{GalProd}(Y_2)$. -/
def IsGalEquivMor {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (Y₁ Y₂ : LFunctor L)
    (F : ∀ T : LAlg L, GalProd gal Y₁ T → GalProd gal Y₂ T) : Prop :=
  ∀ (τ : G) (T : LAlg L) (x : GalProd gal Y₁ (twistLAlg gal τ T)),
    F T (galProdShift gal Y₁ τ T x) = galProdShift gal Y₂ τ T (F (twistLAlg gal τ T) x)

/-- Galois-ascent (diagonal) morphism induced by a family $g : \forall T, Y_1(T) \to Y_2(T)$. -/
def diagMor {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (Y₁ Y₂ : LFunctor L)
    (g : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T)
    (T : LAlg L) (x : GalProd gal Y₁ T) : GalProd gal Y₂ T :=
  fun σ => g (twistLAlg gal σ T) (x σ)

/-- Finite Galois extension data with a $K$-basis $\beta : \mathrm{Fin}\,d \to L$ ($\beta_0 = 1$),
basis multiplication matrices $B_j \in M_d(K)$, and invertible Galois character matrix
$M_{\sigma, j} = \sigma(\beta_j)$. -/
structure FiniteGaloisBasis (K L G : Type) (d : ℕ)
    [Field K] [Field L] [Algebra K L] [Group G] [Fintype G] [DecidableEq G] where
  gal : GaloisAction K L G
  β : Fin d → L
  hd : 0 < d
  β_zero : β ⟨0, hd⟩ = 1
  β_linIndep : ∀ c : Fin d → K, (∑ i : Fin d, algebraMap K L (c i) * β i) = 0 → ∀ i, c i = 0
  mulMat : Fin d → Matrix (Fin d) (Fin d) K
  mulMat_spec : ∀ j k : Fin d, β j * β k = ∑ i : Fin d, algebraMap K L (mulMat j i k) * β i
  idxEquiv : G ≃ Fin d
  charMat_unit :
    IsUnit (((Matrix.of fun (σ : G) (j : Fin d) => gal.act σ (β j)).submatrix id idxEquiv).det)

/-- The $\mathrm{id}$-component polynomial $F_P = \sum_i \beta_i P_i(X) \in L[X_0, \dots, X_{d-1}]$
associated to a $d$-tuple $P \in K[X_0, \dots, X_{d-1}]^d$. -/
noncomputable def polyLift {K L : Type} {d : ℕ} [CommRing K] [CommRing L] [Algebra K L]
    (β : Fin d → L) (P : Fin d → MvPolynomial (Fin d) K) : MvPolynomial (Fin d) L :=
  ∑ i : Fin d, MvPolynomial.C (β i) * MvPolynomial.map (algebraMap K L) (P i)

/-- The Galois linear coordinate $Z_\sigma = \sum_j \sigma(\beta_j) X_j \in L[X_0, \dots, X_{d-1}]$. -/
noncomputable def galoisLinearForm {K L G : Type} {d : ℕ}
    [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (β : Fin d → L) (σ : G) : MvPolynomial (Fin d) L :=
  ∑ j : Fin d, MvPolynomial.C (gal.act σ (β j)) * MvPolynomial.X j

/-- Evaluation map $\Psi : L[Z_\sigma : \sigma \in G] \to L[X_0, \dots, X_{d-1}]$ sending
$Z_\sigma \mapsto \sum_j \sigma(\beta_j) X_j$. -/
noncomputable def galoisCoordMap {K L G : Type} {d : ℕ}
    [CommRing K] [CommRing L] [Algebra K L] [Group G]
    (gal : GaloisAction K L G) (β : Fin d → L) :
    MvPolynomial G L →ₐ[L] MvPolynomial (Fin d) L :=
  MvPolynomial.aeval (galoisLinearForm gal β)

/-- Main theorem establishing the full Galois ascent criteria for varieties, morphisms,
and polynomial maps (in characteristic $0$ and characteristic $2$). -/
theorem main :
    -- Pillar 1: Galois ascent for varieties (Shapiro / Galois descent bijection for GalProd)
    (∀ (K L G : Type) [CommRing K] [CommRing L] [Algebra K L] [Group G]
      (gal : GaloisAction K L G) (Y : LFunctor L) (R : SemilinearGAlg gal),
      Nonempty ({ x : GalProd gal Y R.alg // ∀ τ : G, galProdDiagAct gal Y R τ x = x } ≃
        Y.obj R.alg)) ∧
    -- Pillar 2: Galois ascent for morphisms (exact diagonal / pr_1 factorization criterion)
    (∀ (K L G : Type) [CommRing K] [CommRing L] [Algebra K L] [Group G]
      (gal : GaloisAction K L G) (Y₁ Y₂ : LFunctor L)
      (F : ∀ T : LAlg L, GalProd gal Y₁ T → GalProd gal Y₂ T),
      IsGalEquivMor gal Y₁ Y₂ F →
      ((∃ g : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T, F = diagMor gal Y₁ Y₂ g) ↔
        ∃ g : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T,
          ∀ (T : LAlg L) (x : GalProd gal Y₁ T),
            Y₂.map (twistOneHom gal T) (F T x 1) =
              g T (Y₁.map (twistOneHom gal T) (x 1))) ∧
      ((∀ T : LAlg L, Nonempty (Y₁.obj T)) →
        ∀ (g₁ g₂ : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T),
          diagMor gal Y₁ Y₂ g₁ = diagMor gal Y₁ Y₂ g₂ → g₁ = g₂)) ∧
    -- Pillar 3: 4-way Cauchy-Riemann & Galois-ascent equivalence for polynomials in char 0
    (∀ (K L G : Type) (d : ℕ) [Field K] [Field L] [Algebra K L] [CharZero L]
      [Group G] [Fintype G] [DecidableEq G]
      (B : FiniteGaloisBasis K L G d) (P : Fin d → MvPolynomial (Fin d) K),
      ((∃! Q : Polynomial L,
          polyLift B.β P = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q) ↔
        (∃ D : MvPolynomial (Fin d) L,
          ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D)) ∧
      ((∃ D : MvPolynomial (Fin d) L,
          ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D) ↔
        (∀ j i : Fin d,
          MvPolynomial.pderiv j (P i) =
            ∑ k : Fin d, MvPolynomial.C (B.mulMat j i k) * MvPolynomial.pderiv ⟨0, B.hd⟩ (P k))) ∧
      ((∃ D : MvPolynomial (Fin d) L,
          ∀ j : Fin d, MvPolynomial.pderiv j (polyLift B.β P) = MvPolynomial.C (B.β j) * D) ↔
        (∃ H : MvPolynomial G L,
          galoisCoordMap B.gal B.β H = polyLift B.β P ∧
          ∀ σ : G, σ ≠ 1 → MvPolynomial.pderiv σ H = 0))) ∧
    -- Pillar 4: Characteristic-2 separation (F_4 / F_2 counterexample to differential CR converse)
    (∃ (K L G : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L)
      (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (B : FiniteGaloisBasis K L G 2) (P : Fin 2 → MvPolynomial (Fin 2) K),
      (1 + 1 : K) = 0 ∧
      (∀ j i : Fin 2,
        MvPolynomial.pderiv j (P i) =
          ∑ k : Fin 2, MvPolynomial.C (B.mulMat j i k) * MvPolynomial.pderiv ⟨0, B.hd⟩ (P k)) ∧
      (¬ ∃ Q : Polynomial L,
        polyLift B.β P = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q)) := by
  sorry

end OMA.S_mo_472288
