import Mathlib.Logic.Basic

/-!
# MathOverflow 362827: Frobenius action on de Rham cohomology

Let $X$ be a smooth projective scheme over $k = \mathbb{F}_p$ ($p$ prime). Identifying
$H^*_{\mathrm{dR}}(X/k) \cong H^*_{\mathrm{crys}}(X/k)$, the absolute Frobenius endomorphism
$F : \mathcal{O}_X \to \mathcal{O}_X$, $t \mapsto t^p$, induces a $k$-linear endomorphism $F^*$
of $H^*_{\mathrm{dR}}(X/k)$.

This problem asks:
1. Is $F^*$ always the identity on $H^*_{\mathrm{dR}}(X/\mathbb{F}_p)$?
2. If not, how do we compute $F^*$?
3. What is $F^*$ when $X$ is a projective space $\mathbb{P}^d_{\mathbb{F}_p}$?

The complete answer is:
- **No**, $F^*$ is not the identity in general.
- **How to compute $F^*$**: on the de Rham complex $\Omega^\bullet_{X/\mathbb{F}_p}$,
  $F^*(dg) = d(g^p) = p g^{p-1} dg = 0$ in characteristic $p$, so $F^*$ vanishes identically on
  $\Omega^q_{X/\mathbb{F}_p}$ for every $q \ge 1$. Consequently, the cochain map
  $F^* : \Omega^\bullet_{X/\mathbb{F}_p} \to \Omega^\bullet_{X/\mathbb{F}_p}$ factors through
  the degree-$0$ truncation $\Omega^\bullet_{X/\mathbb{F}_p} \to \mathcal{O}_X[0]$, and on
  cohomology $F^* : H^n_{\mathrm{dR}}(X/\mathbb{F}_p) \to H^n_{\mathrm{dR}}(X/\mathbb{F}_p)$
  factors through $H^n(X, \mathcal{O}_X)$. In particular, whenever $H^n(X, \mathcal{O}_X) = 0$,
  $F^* = 0$ on $H^n_{\mathrm{dR}}(X/\mathbb{F}_p)$.
- **Projective space $\mathbb{P}^d_{\mathbb{F}_p}$**: since
  $H^n(\mathbb{P}^d_{\mathbb{F}_p}, \mathcal{O}_{\mathbb{P}^d}) = 0$ for all $n \ge 1$, we have
  $F^* = 0$ on $H^n_{\mathrm{dR}}(\mathbb{P}^d/\mathbb{F}_p)$ for all $n \ge 1$, while
  $F^* = \mathrm{id}$ on $H^0_{\mathrm{dR}}(\mathbb{P}^d/\mathbb{F}_p) = \mathbb{F}_p$.

We formalize both:
1. The general cochain-complex and hypercohomology factorization theorem (`AddCat`,
   `CochainComplex`, `CochainMap`, `CohomFunctor`, `FrobeniusDeRhamData`).
2. The explicit Čech–de Rham computation on $\mathbb{P}^1_k$ over any prime field $k$ of
   characteristic $p$ (`PrimeFieldData`, `P1H0dR`, `P1H2dR`, `frobForm2`), proving $F^* = \mathrm{id}$
   on $H^0_{\mathrm{dR}}(\mathbb{P}^1_k)$, $F^* = 0$ on $H^2_{\mathrm{dR}}(\mathbb{P}^1_k)$, and
   $H^2_{\mathrm{dR}}(\mathbb{P}^1_k) \neq 0$ (via the residue of $[t^{-1} dt]$), together with a
   concrete prime-field witness (`Nonempty PrimeFieldData.{0}`).
-/

namespace OMA.S_mo_362827

universe u

/-! ## Part 1: Cochain Complexes, Hypercohomology, and Frobenius Factorization -/

/-- A lightweight additive category with a zero object and zero morphisms. -/
structure AddCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  zero : ∀ X Y : Obj, Hom X Y
  zeroObj : Obj
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero_comp : ∀ {X Y Z : Obj} (f : Hom X Y), comp (zero Y Z) f = zero X Z
  comp_zero : ∀ {X Y Z : Obj} (g : Hom Y Z), comp g (zero X Y) = zero X Z
  hom_from_zeroObj : ∀ {X : Obj} (f : Hom zeroObj X), f = zero zeroObj X
  hom_to_zeroObj : ∀ {X : Obj} (f : Hom X zeroObj), f = zero X zeroObj

/-- An object is zero in `A` iff its identity morphism equals the zero morphism. -/
def IsZeroObj (A : AddCat.{u}) (X : A.Obj) : Prop :=
  A.id X = A.zero X X

/-- A non-negatively graded cochain complex in `A`. -/
structure CochainComplex (A : AddCat.{u}) where
  obj : Nat → A.Obj
  d : ∀ n : Nat, A.Hom (obj n) (obj (n + 1))
  d_comp_d : ∀ n : Nat, A.comp (d (n + 1)) (d n) = A.zero (obj n) (obj (n + 2))

/-- A morphism of cochain complexes in `A`. -/
structure CochainMap {A : AddCat.{u}} (C D : CochainComplex A) where
  f : ∀ n : Nat, A.Hom (C.obj n) (D.obj n)
  comm : ∀ n : Nat, A.comp (D.d n) (f n) = A.comp (f (n + 1)) (C.d n)

/-- Composition of cochain maps. -/
def CochainMap.comp {A : AddCat.{u}} {C D E : CochainComplex A}
    (g : CochainMap D E) (h : CochainMap C D) : CochainMap C E where
  f := fun n => A.comp (g.f n) (h.f n)
  comm := fun n =>
    Eq.trans (A.comp_assoc (E.d n) (g.f n) (h.f n)).symm
      (Eq.trans (congrArg (fun m => A.comp m (h.f n)) (g.comm n))
        (Eq.trans (A.comp_assoc (g.f (n + 1)) (D.d n) (h.f n))
          (Eq.trans (congrArg (A.comp (g.f (n + 1))) (h.comm n))
            (A.comp_assoc (g.f (n + 1)) (h.f (n + 1)) (C.d n)).symm)))

/-- The complex $O[0]$ concentrated in degree $0$ with $O$ in degree $0$ and `A.zeroObj` in all
    positive degrees. -/
def degZeroComplex (A : AddCat.{u}) (O : A.Obj) : CochainComplex A where
  obj := fun n => match n with | 0 => O | _ + 1 => A.zeroObj
  d := fun n => match n with
    | 0 => A.zero O A.zeroObj
    | _ + 1 => A.zero A.zeroObj A.zeroObj
  d_comp_d := fun n => match n with
    | 0 => A.zero_comp (A.zero O A.zeroObj)
    | _ + 1 => A.zero_comp (A.zero A.zeroObj A.zeroObj)

/-- A hypercohomology functor $\mathbb{H}^n(X, -)$ from cochain complexes in `A` to `A`. -/
structure CohomFunctor (A : AddCat.{u}) where
  H : Nat → CochainComplex A → A.Obj
  map : ∀ (n : Nat) {C D : CochainComplex A}, CochainMap C D → A.Hom (H n C) (H n D)
  map_comp : ∀ (n : Nat) {C D E : CochainComplex A} (g : CochainMap D E) (h : CochainMap C D),
    map n (CochainMap.comp g h) = A.comp (map n g) (map n h)

/-- A de Rham complex $\Omega^\bullet_{X/\mathbb{F}_p}$ equipped with the Frobenius cochain
    endomorphism $F^*$, which vanishes on all $\Omega^q$ for $q \ge 1$ because
    $F^*(dg) = d(g^p) = p g^{p-1} dg = 0$ in characteristic $p$. -/
structure FrobeniusDeRhamData (A : AddCat.{u}) where
  Ω : CochainComplex A
  F : CochainMap Ω Ω
  F_pos_zero : ∀ n : Nat, F.f (n + 1) = A.zero (Ω.obj (n + 1)) (Ω.obj (n + 1))

/-! ## Part 2: Explicit Čech–de Rham Cohomology of $\mathbb{P}^1_k$ over a Prime Field $k$ -/

/-- A prime field $k = \mathbb{F}_p$ (commutative ring with $1 \neq 0$, characteristic $p > 0$,
    and $x^p = x$ for all $x \in k$). -/
structure PrimeFieldData where
  Carrier : Type u
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_right_neg : ∀ a, add a (neg a) = zero
  p : Nat
  p_pos : p > 0
  char_p : ∀ x : Carrier, (Nat.rec zero (fun _ acc => add x acc) p) = zero
  frob_id : ∀ x : Carrier, (Nat.rec one (fun _ acc => mul x acc) p) = x

/-- Natural-number scalar multiplication $n \cdot x$ in `k`. -/
def nsmul (k : PrimeFieldData.{u}) : Nat → k.Carrier → k.Carrier
  | 0, _ => k.zero
  | n + 1, x => k.add x (nsmul k n x)

/-- Integer scalar multiplication $m \cdot x$ in `k`. -/
def zsmul (k : PrimeFieldData.{u}) : Int → k.Carrier → k.Carrier
  | Int.ofNat n, x => nsmul k n x
  | Int.negSucc n, x => k.neg (nsmul k (n + 1) x)

/-- Natural-number power $x^n$ in `k`. -/
def npow (k : PrimeFieldData.{u}) : Nat → k.Carrier → k.Carrier
  | 0, _ => k.one
  | n + 1, x => k.mul x (npow k n x)

/-- Laurent series / Laurent polynomials $\sum_{n \in \mathbb{Z}} c_n t^n$ with coefficients in `k`. -/
def LaurentPoly (k : PrimeFieldData.{u}) : Type u :=
  Int → k.Carrier

/-- Regular functions on $U_0 = \mathrm{Spec}\, k[t]$: no negative powers of $t$. -/
def IsU0Poly (k : PrimeFieldData.{u}) (f : LaurentPoly k) : Prop :=
  ∀ n : Int, n < 0 → f n = k.zero

/-- Regular functions on $U_1 = \mathrm{Spec}\, k[t^{-1}]$: no positive powers of $t$. -/
def IsU1Poly (k : PrimeFieldData.{u}) (f : LaurentPoly k) : Prop :=
  ∀ n : Int, n > 0 → f n = k.zero

/-- Regular 1-forms on $U_1 = \mathrm{Spec}\, k[t^{-1}]$: elements of
    $k[t^{-1}] d(t^{-1}) = k[t^{-1}] (-t^{-2} dt)$ have zero coefficient at every $t^n dt$
    with $n \ge -1$. -/
def IsU1Form (k : PrimeFieldData.{u}) (ω : LaurentPoly k) : Prop :=
  ∀ n : Int, n ≥ -1 → ω n = k.zero

/-- Formal de Rham differential $d(\sum c_n t^n) = \sum (n+1) c_{n+1} t^n dt$ on $U_{01}$. -/
def dLaurent (k : PrimeFieldData.{u}) (h : LaurentPoly k) : LaurentPoly k :=
  fun n => zsmul k (n + 1) (h (n + 1))

/-- Degree-$1$ Čech–de Rham cochains on $\mathbb{P}^1_k = U_0 \cup U_1$:
    $(h, \omega_0, \omega_1) \in \mathcal{O}(U_{01}) \oplus \Omega^1(U_0) \oplus \Omega^1(U_1)$. -/
structure CechC1 (k : PrimeFieldData.{u}) where
  h : LaurentPoly k
  ω₀ : LaurentPoly k
  hω₀ : IsU0Poly k ω₀
  ω₁ : LaurentPoly k
  hω₁ : IsU1Form k ω₁

/-- Total Čech–de Rham differential $d_{\mathrm{tot}}^1 : C^1 \to C^2 = \Omega^1(U_{01})$,
    sending $(h, \omega_0, \omega_1) \mapsto dh + \omega_1 - \omega_0$. -/
def dTot1 (k : PrimeFieldData.{u}) (c : CechC1 k) : LaurentPoly k :=
  fun n => k.add (dLaurent k c.h n) (k.add (c.ω₁ n) (k.neg (c.ω₀ n)))

/-- Coboundary equivalence relation on $C^2 = \Omega^1(U_{01})$ defining
    $H^2_{\mathrm{dR}}(\mathbb{P}^1_k / k)$. -/
def P1H2Rel (k : PrimeFieldData.{u}) (η₁ η₂ : LaurentPoly k) : Prop :=
  ∃ c : CechC1 k, ∀ n : Int, η₁ n = k.add (η₂ n) (dTot1 k c n)

/-- Second de Rham cohomology $H^2_{\mathrm{dR}}(\mathbb{P}^1_k / k)$ via the Čech–de Rham
    double complex on $\{U_0, U_1\}$. -/
def P1H2dR (k : PrimeFieldData.{u}) : Type u :=
  Quot (P1H2Rel k)

/-- Explicit Frobenius pullback on $C^2 = \Omega^1(U_{01})$:
    $F^*(\sum c_n t^n dt) = \sum c_n^p t^{pn} d(t^p) = \sum (p \cdot c_n^p) t^{pn + p - 1} dt$. -/
def frobForm2 (k : PrimeFieldData.{u}) (η : LaurentPoly k) : LaurentPoly k :=
  fun m =>
    if (m + 1) % (Int.ofNat k.p) = 0 then
      nsmul k k.p (npow k k.p (η ((m + 1) / (Int.ofNat k.p) - 1)))
    else
      k.zero

/-- Zeroth de Rham cohomology $H^0_{\mathrm{dR}}(\mathbb{P}^1_k / k)$: closed global
    $0$-cocycles $(f_0, f_1) \in \mathcal{O}(U_0) \times \mathcal{O}(U_1)$ with $f_0 = f_1$ on
    $U_{01}$ and $df_0 = 0$. -/
structure P1H0dR (k : PrimeFieldData.{u}) where
  f₀ : LaurentPoly k
  f₁ : LaurentPoly k
  hf₀ : IsU0Poly k f₀
  hf₁ : IsU1Poly k f₁
  glue : ∀ n : Int, f₀ n = f₁ n
  closed : ∀ n : Int, dLaurent k f₀ n = k.zero

/-- Frobenius pullback on a global $0$-cocycle $f \in H^0_{\mathrm{dR}}(\mathbb{P}^1_k / k)$:
    acts on the constant term by $c \mapsto c^p$ (and vanishes on all nonzero degrees). -/
def frobH0 (k : PrimeFieldData.{u}) (x : P1H0dR k) : P1H0dR k where
  f₀ := fun n => if n = 0 then npow k k.p (x.f₀ 0) else k.zero
  f₁ := fun n => if n = 0 then npow k k.p (x.f₁ 0) else k.zero
  hf₀ := fun _ hn => if_neg (Int.ne_of_lt hn)
  hf₁ := fun _ hn => if_neg (Int.ne_of_gt hn)
  glue := fun n =>
    if h0 : n = 0 then
      Eq.trans (if_pos h0) (Eq.trans (congrArg (npow k k.p) (x.glue 0)) (if_pos h0).symm)
    else
      Eq.trans (if_neg h0) (if_neg h0).symm
  closed := fun n =>
    if h0 : n + 1 = 0 then
      Eq.trans (congrArg (fun m => zsmul k m (if n + 1 = 0 then npow k k.p (x.f₀ 0) else k.zero)) h0)
        rfl
    else
      Eq.trans (congrArg (zsmul k (n + 1)) (if_neg h0))
        (match n + 1 with
        | Int.ofNat 0 => rfl
        | Int.ofNat (m + 1) =>
          Eq.trans
            (congrArg (fun a => k.add k.zero a)
              (Nat.rec (motive := fun j => nsmul k j k.zero = k.zero)
                rfl (fun _ ih => Eq.trans (k.zero_add _) ih) m))
            (k.zero_add k.zero)
        | Int.negSucc m =>
          Eq.trans
            (congrArg k.neg
              (Eq.trans
                (congrArg (fun a => k.add k.zero a)
                  (Nat.rec (motive := fun j => nsmul k j k.zero = k.zero)
                    rfl (fun _ ih => Eq.trans (k.zero_add _) ih) m))
                (k.zero_add k.zero)))
            (Eq.trans (k.zero_add (k.neg k.zero)).symm (k.add_right_neg k.zero)))

/-- **Main Theorem (MathOverflow 362827):**
    1. **General factorization & computation of $F^*$ on $H^*_{\mathrm{dR}}(X/\mathbb{F}_p)$:**
       On any de Rham complex $\Omega^\bullet$ in characteristic $p$ where $F^*$ vanishes in
       positive degrees, $F^*$ factors through the degree-$0$ truncation $\mathcal{O}_X[0]$.
       Hence on every hypercohomology group $H^n_{\mathrm{dR}}(X/\mathbb{F}_p)$, $F^*$ factors
       through $H^n(X, \mathcal{O}_X)$, and vanishes identically whenever $H^n(X, \mathcal{O}_X) = 0$
       (in particular for all $n \ge 1$ on projective space $\mathbb{P}^d_{\mathbb{F}_p}$).
    2. **Explicit computation on $\mathbb{P}^1_k$ and disproof that $F^* = \mathrm{id}$:**
       For every prime field $k$ of characteristic $p$:
       - $F^* = \mathrm{id}$ on $H^0_{\mathrm{dR}}(\mathbb{P}^1_k / k)$;
       - $F^*$ on $C^2 = \Omega^1(U_{01})$ descends to a map $F_2 : H^2_{\mathrm{dR}}(\mathbb{P}^1_k/k) \to H^2_{\mathrm{dR}}(\mathbb{P}^1_k/k)$ which is identically zero;
       - $H^2_{\mathrm{dR}}(\mathbb{P}^1_k / k)$ is nonzero, so there exists $\alpha \in H^2_{\mathrm{dR}}(\mathbb{P}^1_k / k)$ with $F_2(\alpha) \neq \alpha$;
       - and there exists a concrete prime field (`Nonempty PrimeFieldData.{0}`). -/
theorem main :
    (∀ (A : AddCat.{u}) (D : FrobeniusDeRhamData A),
      (∃ (π₀ : CochainMap D.Ω (degZeroComplex A (D.Ω.obj 0)))
         (ιF : CochainMap (degZeroComplex A (D.Ω.obj 0)) D.Ω),
        CochainMap.comp ιF π₀ = D.F) ∧
      (∀ (HH : CohomFunctor A) (n : Nat),
        (∃ (e : A.Hom (HH.H n D.Ω) (HH.H n (degZeroComplex A (D.Ω.obj 0))))
           (j : A.Hom (HH.H n (degZeroComplex A (D.Ω.obj 0))) (HH.H n D.Ω)),
          A.comp j e = HH.map n D.F) ∧
        (IsZeroObj A (HH.H n (degZeroComplex A (D.Ω.obj 0))) →
          HH.map n D.F = A.zero (HH.H n D.Ω) (HH.H n D.Ω)))) ∧
    (∀ k : PrimeFieldData.{u},
      (∀ x : P1H0dR k, frobH0 k x = x) ∧
      (∃ F₂ : P1H2dR k → P1H2dR k,
        (∀ η : LaurentPoly k, F₂ (Quot.mk (P1H2Rel k) η) = Quot.mk (P1H2Rel k) (frobForm2 k η)) ∧
        (∀ α : P1H2dR k, F₂ α = Quot.mk (P1H2Rel k) (fun _ => k.zero)) ∧
        (∃ α : P1H2dR k, F₂ α ≠ α))) ∧
    Nonempty PrimeFieldData.{0} := by
  sorry

end OMA.S_mo_362827
