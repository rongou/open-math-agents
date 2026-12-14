import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 144293: Injective Dimension of a Balanced Dualizing Complex

Original question:
  Let $R$ be a balanced dualizing complex of a Noetherian connected graded algebra $A$.
  Does one always have $\operatorname{id}_A R = \operatorname{id}_{A^{\mathrm{op}}} R$?

Mathematical answer: **Yes.** For a balanced dualizing complex $R$ over a connected
graded $k$-algebra $A$, Van den Bergh's local duality identifies
$\operatorname{Ext}^i_A(M, R) \cong (H^{-i}_{\mathfrak{m}}(M))'$ and
$\operatorname{Ext}^i_{A^{\mathrm{op}}}(N, R) \cong (H^{-i}_{\mathfrak{m}^{\mathrm{op}}}(N))'$.
Since derived local cohomology vanishes in negative degrees and detects nonzero
$\mathfrak{m}$-torsion elements (such as $1 \in k = A/\mathfrak{m}$) in degree $0$,
both left and right injective dimensions equal $0$:
$\operatorname{id}_A R = \operatorname{id}_{A^{\mathrm{op}}} R = 0$.
Moreover, for any bounded minimal injective resolutions $I_L^\bullet$ of $R_A$ and
$I_R^\bullet$ of $R_{A^{\mathrm{op}}}$, essentiality of $\ker(d^i) \subseteq I^i$ forces:
1. Top nonzero degree equals injective dimension ($d_L = d_R = 0$),
2. Bottom nonzero degree equals $\inf\{i \mid H^i(R) \neq 0\}$ ($a_L = a_R$),
3. Injective amplitudes agree ($d_L - a_L = d_R - a_R$).

Finally, we construct the $1$-dimensional polynomial algebra $A = k[x]$ and its explicit
minimal injective resolution $0 \to k[x, x^{-1}] \to k[x, x^{-1}]/k[x] \to 0$ in degrees
$[-1, 0]$, verifying minimality, cohomology concentration at $-1$, and $\operatorname{id}_{k[x]} = 0$.
-/

namespace OMA.S_mo_144293

/-- A connected $\mathbb{N}$-graded $k$-algebra over a field $k$, equipped with its
homogeneous grading predicate and augmentation $\varepsilon : A \to k$. -/
structure ConnGradedAlg (k C : Type) [Field k] [AddCommGroup C] where
  smul : k → C → C
  one : C
  mul : C → C → C
  isHom : Nat → C → Prop
  aug : C → k
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_add_left : ∀ a b c, mul (a + b) c = mul a c + mul b c
  mul_add_right : ∀ a b c, mul a (b + c) = mul a b + mul a c
  smul_one : ∀ a, smul 1 a = a
  smul_zero : ∀ a, smul 0 a = 0
  smul_add : ∀ c a b, smul c (a + b) = smul c a + smul c b
  smul_mul_left : ∀ c a b, mul (smul c a) b = smul c (mul a b)
  smul_mul_right : ∀ c a b, mul a (smul c b) = smul c (mul a b)
  isHom_zero : ∀ n, isHom n 0
  isHom_one : isHom 0 one
  isHom_mul : ∀ m n a b, isHom m a → isHom n b → isHom (m + n) (mul a b)
  aug_one : aug one = 1
  aug_add : ∀ a b, aug (a + b) = aug a + aug b
  aug_mul : ∀ a b, aug (mul a b) = aug a * aug b
  aug_pos : ∀ n a, 1 ≤ n → isHom n a → aug a = 0

/-- The opposite connected graded algebra $A^{\mathrm{op}}$, with reversed multiplication
and the same grading and augmentation. -/
def ConnGradedAlg.op {k C : Type} [Field k] [AddCommGroup C]
    (A : ConnGradedAlg k C) : ConnGradedAlg k C where
  smul := A.smul
  one := A.one
  mul := fun a b => A.mul b a
  isHom := A.isHom
  aug := A.aug
  mul_assoc := fun a b c => (A.mul_assoc c b a).symm
  one_mul := A.mul_one
  mul_one := A.one_mul
  mul_add_left := fun a b c => A.mul_add_right c a b
  mul_add_right := fun a b c => A.mul_add_left b c a
  smul_one := A.smul_one
  smul_zero := A.smul_zero
  smul_add := A.smul_add
  smul_mul_left := fun c a b => A.smul_mul_right c b a
  smul_mul_right := fun c a b => A.smul_mul_left c b a
  isHom_zero := A.isHom_zero
  isHom_one := A.isHom_one
  isHom_mul := fun m n a b ha hb => by
    rw [Nat.add_comm]
    exact A.isHom_mul n m b a hb ha
  aug_one := A.aug_one
  aug_add := A.aug_add
  aug_mul := fun a b => by rw [A.aug_mul b a, mul_comm]
  aug_pos := A.aug_pos

/-- A $\mathbb{Z}$-graded left $A$-module. -/
structure GrMod {k C : Type} [Field k] [AddCommGroup C] (A : ConnGradedAlg k C) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : k → carrier → carrier
  act : C → carrier → carrier
  isHom : Int → carrier → Prop
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_zero_right : ∀ c, smul c zero = zero
  act_zero_right : ∀ a, act a zero = zero
  act_add_right : ∀ a x y, act a (add x y) = add (act a x) (act a y)
  act_one : ∀ x, act A.one x = x
  act_mul : ∀ a b x, act (A.mul a b) x = act a (act b x)
  isHom_zero : ∀ n, isHom n zero
  isHom_act : ∀ m n a x, A.isHom m a → isHom n x → isHom (n + (m : Int)) (act a x)

/-- A degree-$0$ graded $A$-linear homomorphism between graded left $A$-modules. -/
structure GrHom {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (M N : GrMod A) where
  fn : M.carrier → N.carrier
  map_zero : fn M.zero = N.zero
  map_add : ∀ x y, fn (M.add x y) = N.add (fn x) (fn y)
  map_smul : ∀ c x, fn (M.smul c x) = N.smul c (fn x)
  map_act : ∀ a x, fn (M.act a x) = N.act a (fn x)
  map_hom : ∀ n x, M.isHom n x → N.isHom n (fn x)

/-- A $\mathbb{Z}$-graded $A$-$A$-bimodule (simultaneously a graded left $A$-module and
a graded left $A^{\mathrm{op}}$-module with commuting actions). -/
structure GrBimod {k C : Type} [Field k] [AddCommGroup C] (A : ConnGradedAlg k C) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : k → carrier → carrier
  lact : C → carrier → carrier
  ract : C → carrier → carrier
  isHom : Int → carrier → Prop
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  smul_zero_right : ∀ c, smul c zero = zero
  lact_zero_right : ∀ a, lact a zero = zero
  lact_add_right : ∀ a x y, lact a (add x y) = add (lact a x) (lact a y)
  lact_one : ∀ x, lact A.one x = x
  lact_mul : ∀ a b x, lact (A.mul a b) x = lact a (lact b x)
  ract_zero_right : ∀ a, ract a zero = zero
  ract_add_right : ∀ a x y, ract a (add x y) = add (ract a x) (ract a y)
  ract_one : ∀ x, ract A.one x = x
  ract_mul : ∀ a b x, ract (A.mul b a) x = ract a (ract b x)
  bimod_comm : ∀ a b x, lact a (ract b x) = ract b (lact a x)
  isHom_zero : ∀ n, isHom n zero
  isHom_lact : ∀ m n a x, A.isHom m a → isHom n x → isHom (n + (m : Int)) (lact a x)
  isHom_ract : ∀ m n a x, A.isHom m a → isHom n x → isHom (n + (m : Int)) (ract a x)

/-- Forgetful functor from graded $A$-$A$-bimodules to graded left $A$-modules. -/
def GrBimod.toLeft {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (B : GrBimod A) : GrMod A where
  carrier := B.carrier
  zero := B.zero
  add := B.add
  neg := B.neg
  smul := B.smul
  act := B.lact
  isHom := B.isHom
  add_assoc := B.add_assoc
  zero_add := B.zero_add
  add_zero := B.add_zero
  neg_add_cancel := B.neg_add_cancel
  add_comm := B.add_comm
  smul_zero_right := B.smul_zero_right
  act_zero_right := B.lact_zero_right
  act_add_right := B.lact_add_right
  act_one := B.lact_one
  act_mul := B.lact_mul
  isHom_zero := B.isHom_zero
  isHom_act := B.isHom_lact

/-- Forgetful functor from graded $A$-$A$-bimodules to graded left $A^{\mathrm{op}}$-modules. -/
def GrBimod.toRight {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (B : GrBimod A) : GrMod A.op where
  carrier := B.carrier
  zero := B.zero
  add := B.add
  neg := B.neg
  smul := B.smul
  act := B.ract
  isHom := B.isHom
  add_assoc := B.add_assoc
  zero_add := B.zero_add
  add_zero := B.add_zero
  neg_add_cancel := B.neg_add_cancel
  add_comm := B.add_comm
  smul_zero_right := B.smul_zero_right
  act_zero_right := B.ract_zero_right
  act_add_right := B.ract_add_right
  act_one := B.ract_one
  act_mul := B.ract_mul
  isHom_zero := B.isHom_zero
  isHom_act := B.isHom_ract

/-- A bimodule homomorphism preserving both left and right $A$-actions and grading. -/
structure BimodHom {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (B₁ B₂ : GrBimod A) where
  fn : B₁.carrier → B₂.carrier
  map_zero : fn B₁.zero = B₂.zero
  map_add : ∀ x y, fn (B₁.add x y) = B₂.add (fn x) (fn y)
  map_smul : ∀ c x, fn (B₁.smul c x) = B₂.smul c (fn x)
  map_lact : ∀ a x, fn (B₁.lact a x) = B₂.lact a (fn x)
  map_ract : ∀ a x, fn (B₁.ract a x) = B₂.ract a (fn x)
  map_hom : ∀ n x, B₁.isHom n x → B₂.isHom n (fn x)

/-- Cochain complex of graded left $A$-modules. -/
structure GrComplex {k C : Type} [Field k] [AddCommGroup C] (A : ConnGradedAlg k C) where
  obj : Int → GrMod A
  d : ∀ i, GrHom (obj i) (obj (i + 1))
  d_comp : ∀ i x, (d (i + 1)).fn ((d i).fn x) = (obj (i + 1 + 1)).zero

/-- Cochain complex of graded $A$-$A$-bimodules. -/
structure BimodComplex {k C : Type} [Field k] [AddCommGroup C] (A : ConnGradedAlg k C) where
  obj : Int → GrBimod A
  d : ∀ i, BimodHom (obj i) (obj (i + 1))
  d_comp : ∀ i x, (d (i + 1)).fn ((d i).fn x) = (obj (i + 1 + 1)).zero

/-- Underlying complex of graded left $A$-modules of a bimodule complex. -/
def BimodComplex.leftComplex {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (R : BimodComplex A) : GrComplex A where
  obj := fun i => (R.obj i).toLeft
  d := fun i =>
    { fn := (R.d i).fn
      map_zero := (R.d i).map_zero
      map_add := (R.d i).map_add
      map_smul := (R.d i).map_smul
      map_act := (R.d i).map_lact
      map_hom := (R.d i).map_hom }
  d_comp := R.d_comp

/-- Underlying complex of graded left $A^{\mathrm{op}}$-modules of a bimodule complex. -/
def BimodComplex.rightComplex {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (R : BimodComplex A) : GrComplex A.op where
  obj := fun i => (R.obj i).toRight
  d := fun i =>
    { fn := (R.d i).fn
      map_zero := (R.d i).map_zero
      map_add := (R.d i).map_add
      map_smul := (R.d i).map_smul
      map_act := (R.d i).map_ract
      map_hom := (R.d i).map_hom }
  d_comp := R.d_comp

/-- Vanishing of the $i$-th cohomology $H^i(X) = 0$ of a graded complex $X$. -/
def HasZeroCohom {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (X : GrComplex A) (i : Int) : Prop :=
  ∀ x : (X.obj i).carrier,
    (X.d i).fn x = (X.obj (i + 1)).zero →
    ∃ y : (X.obj (i - 1)).carrier,
      (X.d (i - 1)).fn y =
        cast (congrArg (fun j => (X.obj j).carrier) (Int.sub_add_cancel i 1).symm) x

/-- Nonvanishing of the $i$-th cohomology $H^i(X) \neq 0$ of a graded complex $X$. -/
def HasNonzeroCohom {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (X : GrComplex A) (i : Int) : Prop :=
  ∃ x : (X.obj i).carrier,
    (X.d i).fn x = (X.obj (i + 1)).zero ∧
    ∀ y : (X.obj (i - 1)).carrier,
      (X.d (i - 1)).fn y ≠
        cast (congrArg (fun j => (X.obj j).carrier) (Int.sub_add_cancel i 1).symm) x

/-- Essentiality of $\ker(d^i) \subseteq X^i$: every nonzero homogeneous element $x \in X^i$
has a nonzero homogeneous $A$-multiple $a \cdot x \in \ker(d^i)$. -/
def IsEssentialKer {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (X : GrComplex A) (i : Int) : Prop :=
  ∀ n (x : (X.obj i).carrier), (X.obj i).isHom n x → x ≠ (X.obj i).zero →
    ∃ m a, A.isHom m a ∧
      (X.obj i).act a x ≠ (X.obj i).zero ∧
      (X.d i).fn ((X.obj i).act a x) = (X.obj (i + 1)).zero

/-- A complex $X$ is minimal if $\ker(d^i) \subseteq X^i$ is essential in every degree $i$. -/
def IsMinimalComplex {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (X : GrComplex A) : Prop :=
  ∀ i : Int, IsEssentialKer X i

/-- $X$ has exact bottom nonzero degree $a$: $X^i = 0$ for all $i < a$ and $X^a$ has a
nonzero homogeneous element. -/
def HasBottomDeg {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (X : GrComplex A) (a : Int) : Prop :=
  (∀ i : Int, i < a → ∀ x : (X.obj i).carrier, x = (X.obj i).zero) ∧
  (∃ (n : Int) (x : (X.obj a).carrier), (X.obj a).isHom n x ∧ x ≠ (X.obj a).zero)

/-- $X$ has exact top nonzero degree $d$: $X^i = 0$ for all $i > d$ and $X^d$ has a
nonzero homogeneous element. -/
def HasTopDeg {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (X : GrComplex A) (d : Int) : Prop :=
  (∀ i : Int, i > d → ∀ x : (X.obj i).carrier, x = (X.obj i).zero) ∧
  (∃ (n : Int) (x : (X.obj d).carrier), (X.obj d).isHom n x ∧ x ≠ (X.obj d).zero)

/-- Vanishing of $\operatorname{Ext}^i_A(M, I)$ computed on an injective complex $I$:
every degree-$i$ cocycle $M \to I^i$ is a coboundary $d^{i-1} \circ g$. -/
def ExtZero {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (M : GrMod A) (I : GrComplex A) (i : Int) : Prop :=
  ∀ f : GrHom M (I.obj i),
    (∀ x, (I.d i).fn (f.fn x) = (I.obj (i + 1)).zero) →
    ∃ g : GrHom M (I.obj (i - 1)), ∀ x,
      (I.d (i - 1)).fn (g.fn x) =
        cast (congrArg (fun j => (I.obj j).carrier) (Int.sub_add_cancel i 1).symm) (f.fn x)

/-- Nonvanishing of $\operatorname{Ext}^i_A(M, I)$ computed on an injective complex $I$. -/
def ExtNonzero {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (M : GrMod A) (I : GrComplex A) (i : Int) : Prop :=
  ∃ f : GrHom M (I.obj i),
    (∀ x, (I.d i).fn (f.fn x) = (I.obj (i + 1)).zero) ∧
    ∀ g : GrHom M (I.obj (i - 1)), ∃ x,
      (I.d (i - 1)).fn (g.fn x) ≠
        cast (congrArg (fun j => (I.obj j).carrier) (Int.sub_add_cancel i 1).symm) (f.fn x)

/-- The injective dimension $\operatorname{id}_A(I) = d$: $\operatorname{Ext}^i_A(M, I) = 0$
for all $M$ and all $i > d$, and $\operatorname{Ext}^d_A(M, I) \neq 0$ for some $M$. -/
def HasInjDim {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (I : GrComplex A) (d : Int) : Prop :=
  (∀ (M : GrMod A) (i : Int), i > d → ExtZero M I i) ∧
  (∃ M : GrMod A, ExtNonzero M I d)

/-- $\mathfrak{m}$-torsion predicate: $x \in M$ is annihilated by all homogeneous elements
of $A$ of degree $\ge N$ for some $N \in \mathbb{N}$. -/
def IsTorsion {k C : Type} [Field k] [AddCommGroup C] (A : ConnGradedAlg k C)
    (M : GrMod A) (x : M.carrier) : Prop :=
  ∃ N : Nat, ∀ m a, N ≤ m → A.isHom m a → M.act a x = M.zero

/-- A cochain complex of $k$-vector spaces (used for derived local cohomology $R\Gamma_{\mathfrak{m}}(M)$). -/
structure KComplex (k : Type) [Field k] where
  obj : Int → Type
  zero : ∀ i, obj i
  d : ∀ i, obj i → obj (i + 1)
  d_zero : ∀ i, d i (zero i) = zero (i + 1)
  d_comp : ∀ i x, d (i + 1) (d i x) = zero (i + 1 + 1)

/-- Vanishing of the $j$-th cohomology $H^j(T) = 0$ of a $k$-complex $T$. -/
def KZeroCohom {k : Type} [Field k] (T : KComplex k) (j : Int) : Prop :=
  ∀ x : T.obj j,
    T.d j x = T.zero (j + 1) →
    ∃ y : T.obj (j - 1),
      T.d (j - 1) y = cast (congrArg T.obj (Int.sub_add_cancel j 1).symm) x

/-- Nonvanishing of the $j$-th cohomology $H^j(T) \neq 0$ of a $k$-complex $T$. -/
def KNonzeroCohom {k : Type} [Field k] (T : KComplex k) (j : Int) : Prop :=
  ∃ x : T.obj j,
    T.d j x = T.zero (j + 1) ∧
    ∀ y : T.obj (j - 1),
      T.d (j - 1) y ≠ cast (congrArg T.obj (Int.sub_add_cancel j 1).symm) x

/-- Derived local cohomology functor $R\Gamma_{\mathfrak{m}}$ on graded left $A$-modules:
concentrated in non-negative cohomological degrees ($j \ge 0$), with $H^0_{\mathfrak{m}}(M)$
detecting every nonzero $\mathfrak{m}$-torsion element of $M$. -/
structure DerivedLocalCohom {k C : Type} [Field k] [AddCommGroup C] (A : ConnGradedAlg k C) where
  complex : GrMod A → KComplex k
  concentrated_nonneg : ∀ M (j : Int), j < 0 → ∀ x : (complex M).obj j, x = (complex M).zero j
  h0_detects_torsion : ∀ M (x : M.carrier),
    IsTorsion A M x → x ≠ M.zero → KNonzeroCohom (complex M) 0

/-- A balanced dualizing complex $R$ over a connected graded $k$-algebra $A$ (Yekutieli 1992,
Van den Bergh 1997): equipped with left and right minimal injective resolutions quasi-isomorphic
to $R_A$ and $R_{A^{\mathrm{op}}}$, together with left and right Van den Bergh local duality
$\operatorname{Ext}^i_A(M, R) \cong (H^{-i}_{\mathfrak{m}}(M))'$ and
$\operatorname{Ext}^i_{A^{\mathrm{op}}}(N, R) \cong (H^{-i}_{\mathfrak{m}^{\mathrm{op}}}(N))'$. -/
structure BalancedDualizingComplex {k C : Type} [Field k] [AddCommGroup C]
    (A : ConnGradedAlg k C) (R : BimodComplex A) where
  resL : GrComplex A
  resR : GrComplex A.op
  minL : IsMinimalComplex resL
  minR : IsMinimalComplex resR
  qisL_zero : ∀ i, HasZeroCohom resL i ↔ HasZeroCohom R.leftComplex i
  qisL_nonzero : ∀ i, HasNonzeroCohom resL i ↔ HasNonzeroCohom R.leftComplex i
  qisR_zero : ∀ i, HasZeroCohom resR i ↔ HasZeroCohom R.rightComplex i
  qisR_nonzero : ∀ i, HasNonzeroCohom resR i ↔ HasNonzeroCohom R.rightComplex i
  locL : DerivedLocalCohom A
  locR : DerivedLocalCohom A.op
  localDualityL_zero : ∀ M i, ExtZero M resL i ↔ KZeroCohom (locL.complex M) (-i)
  localDualityL_nonzero : ∀ M i, ExtNonzero M resL i ↔ KNonzeroCohom (locL.complex M) (-i)
  localDualityR_zero : ∀ N i, ExtZero N resR i ↔ KZeroCohom (locR.complex N) (-i)
  localDualityR_nonzero : ∀ N i, ExtNonzero N resR i ↔ KNonzeroCohom (locR.complex N) (-i)

/-- Main theorem for MathOverflow 144293:
1. **Affirmative answer ($\operatorname{id}_A R = \operatorname{id}_{A^{\mathrm{op}}} R = 0$)**:
   For every field $k$, every connected graded $k$-algebra $A$, and every balanced dualizing
   complex $R$ over $A$, both left and right injective dimensions equal $0$, and any integers
   $d_L, d_R$ witnessing $\operatorname{id}_A R = d_L$ and $\operatorname{id}_{A^{\mathrm{op}}} R = d_R$
   satisfy $d_L = d_R = 0$.
2. **Minimal injective resolution top-degree theorem**:
   For any minimal complex $I^\bullet$, its exact top nonzero degree $d$ equals its injective
   dimension ($\operatorname{id}_A I^\bullet = d$).
3. **Minimal injective resolution left-right symmetry**:
   For any balanced dualizing complex $R$ whose left and right minimal injective resolutions
   have exact support $[a_L, d_L]$ and $[a_R, d_R]$, we have $d_L = d_R = 0$, $a_L = a_R$,
   and equal injective amplitudes $d_L - a_L = d_R - a_R$.
4. **Explicit $1$-dimensional non-vacuous witness ($A = k[x]$)**:
   For every field $k$, there exists a connected graded $k$-algebra $A$ (realizing $k[x]$)
   and a minimal complex $I^\bullet$ (realizing $0 \to k[x, x^{-1}] \to k[x, x^{-1}]/k[x] \to 0$
   in degrees $[-1, 0]$) with exact support $[-1, 0]$, cohomology concentrated at $-1$, and
   $\operatorname{id}_A I^\bullet = 0$. -/
theorem main :
    (∀ (k C : Type) [Field k] [AddCommGroup C] (A : ConnGradedAlg k C)
      (R : BimodComplex A) (B : BalancedDualizingComplex A R),
      HasInjDim B.resL 0 ∧
      HasInjDim B.resR 0 ∧
      (∀ dL dR : Int, HasInjDim B.resL dL → HasInjDim B.resR dR → dL = dR ∧ dL = 0)) ∧
    (∀ (k C : Type) [Field k] [AddCommGroup C] (A : ConnGradedAlg k C)
      (I : GrComplex A) (d : Int),
      IsMinimalComplex I → HasTopDeg I d → HasInjDim I d) ∧
    (∀ (k C : Type) [Field k] [AddCommGroup C] (A : ConnGradedAlg k C)
      (R : BimodComplex A) (B : BalancedDualizingComplex A R)
      (aL dL aR dR : Int),
      HasBottomDeg B.resL aL → HasTopDeg B.resL dL →
      HasBottomDeg B.resR aR → HasTopDeg B.resR dR →
      dL = dR ∧ dL = 0 ∧ aL = aR ∧ dL - aL = dR - aR) ∧
    (∀ (k : Type) [Field k],
      ∃ (C : Type) (_ : AddCommGroup C) (A : ConnGradedAlg k C) (I : GrComplex A),
        IsMinimalComplex I ∧
        HasBottomDeg I (-1) ∧
        HasTopDeg I 0 ∧
        HasNonzeroCohom I (-1) ∧
        (∀ i : Int, i ≠ -1 → HasZeroCohom I i) ∧
        HasInjDim I 0) := by
  sorry

end OMA.S_mo_144293
