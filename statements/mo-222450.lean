import Mathlib.Logic.Basic

/-!
# MO-222450: The Normalized Blowup

Let $X$ be a normal variety over $\mathbb{C}$ with a singular point $x \in X$,
and let $f : Y^\nu \to X$ be the normalized blowup at $x$ (the composition of the
blowup $Y := \mathrm{Bl}_x(X) \to X$ and the normalization $Y^\nu \to Y$).
Let $E \subset Y$ be the exceptional divisor and $E'$ its pullback to $Y^\nu$.
Since $-E'$ is $f$-ample, $I := f_* \mathcal{O}_{Y^\nu}(-a E')$ generates
$\bigoplus_{n \ge 0} f_* \mathcal{O}_{Y^\nu}(-n a E')$ for some $a > 0$.

- **Q1**: Why is $I$ an $\mathfrak{m}_{X,x}$-primary ideal in $\mathcal{O}_X$?
- **Q2**: What is the blowup of $X$ along $I$? Is it $Y$ or $Y^\nu$?

We formalize both answers in three concrete parts:

1. **Q1 ($\mathfrak{m}$-primary criterion and integral closure of ideal powers)**:
   For any commutative ring $R$ and maximal ideal $\mathfrak{m} \subset R$, every
   ideal $I$ satisfying $\mathfrak{m}^a \subseteq I \subseteq \mathfrak{m}$ for
   some $a \ge 1$ is $\mathfrak{m}$-primary and satisfies
   $\mathrm{Supp}(R/I) = \{\mathfrak{m}\}$. Moreover, for any $a \ge 1$, the
   integral closure $\overline{\mathfrak{m}^a}$ (the algebraic model of
   $f_* \mathcal{O}_{Y^\nu}(-a E')$) satisfies
   $\mathfrak{m}^a \subseteq \overline{\mathfrak{m}^a} \subseteq \mathfrak{m}$,
   so every ideal $I$ with $\mathfrak{m}^a \subseteq I \subseteq \overline{\mathfrak{m}^a}$
   is $\mathfrak{m}$-primary.

2. **Q2 (Positive identification $\mathrm{Bl}_I(X) \cong Y^\nu$)**:
   For any $\mathbb{N}$-graded subring $S = \bigoplus_{n \ge 0} S_n$ of a
   commutative ring $A$, any $a \ge 1$, and any homogeneous $g \in S_d$ ($d \ge 1$),
   the degree-$0$ homogeneous localization $(S[g^{-1}])_0$ is canonically ring-isomorphic
   to that of the $a$-th Veronese subalgebra $(S^{(a)}[(g^a)^{-1}])_0$. Consequently,
   when $I = S_a$ generates $S^{(a)}$ in degree $1$ (i.e., $S^{(a)} = \mathrm{Rees}(I)$),
   the affine charts of $\mathrm{Bl}_I(X) = \mathrm{Proj}(\mathrm{Rees}(I))$ are
   canonically isomorphic to those of $Y^\nu = \mathrm{Proj}(S)$.

3. **Q2 (Sharp separation $Y^\nu \not\cong Y$)**:
   On the concrete surface singularity $X : z^2 = x^4 + y^4$ over $\mathbb{F}_3$,
   we construct the coordinate ring $R_X = \mathbb{F}_3[x, y, z]/(z^2 - x^4 - y^4)$,
   the $x$-chart $A_x = \mathbb{F}_3[x, y_1, z_1]/(z_1^2 - x^2(1 + y_1^4))$ of the
   unnormalized blowup $Y = \mathrm{Bl}_{\mathfrak{m}_X}(X)$, and the $x^2$-chart
   $A^\nu_{x^2} = \mathbb{F}_3[x, y_1, u]/(u^2 - (1 + y_1^4))$ of the normalized
   blowup $Y^\nu = \mathrm{Bl}_{\overline{\mathfrak{m}_X^2}}(X)$. We show that
   $z \in \overline{\mathfrak{m}_X^2} \setminus \mathfrak{m}_X^2$ and that the
   canonical birational chart map $\iota : A_x \hookrightarrow A^\nu_{x^2}$ is
   injective, finite integral, and strictly non-surjective ($u = z_1/x \notin \mathrm{im}(\iota)$
   satisfies $u^2 = \iota(1 + y_1^4)$), proving $Y$ is non-normal and $\mathrm{Bl}_I(X) = Y^\nu \not\cong Y$.
-/

namespace OMA.S_mo_222450

/-! ### Part 1: Commutative Rings, Maximal/Primary Ideals, and Integral Closure of Ideal Powers -/

/-- A commutative ring with `1`. -/
structure CRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Nonnegative integer power in a commutative ring. -/
def ringPow (R : CRing) (x : R.carrier) : Nat → R.carrier
  | 0 => R.one
  | n + 1 => R.mul x (ringPow R x n)

/-- Finite sum over `Fin n` in a commutative ring. -/
def ringSumFin (R : CRing) : (n : Nat) → (Fin n → R.carrier) → R.carrier
  | 0, _ => R.zero
  | n + 1, g =>
      R.add (ringSumFin R n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (g ⟨n, Nat.lt_succ_self n⟩)

/-- An ideal of a commutative ring `R`. -/
structure Ideal (R : CRing) where
  mem : R.carrier → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (R.add a b)
  mul_mem : ∀ (r : R.carrier) {a}, mem a → mem (R.mul r a)

/-- A prime ideal of `R`. -/
structure IsPrimeIdeal (R : CRing) (p : Ideal R) : Prop where
  proper : ¬ p.mem R.one
  mul_or : ∀ {a b}, p.mem (R.mul a b) → p.mem a ∨ p.mem b

/-- A maximal ideal of `R`: proper, and every element outside `m` is invertible mod `m`. -/
structure IsMaximalIdeal (R : CRing) (m : Ideal R) : Prop where
  proper : ¬ m.mem R.one
  comaximal : ∀ r, ¬ m.mem r → ∃ s m0, m.mem m0 ∧ R.add (R.mul r s) m0 = R.one

/-- An `m`-primary ideal `I` of `R`: proper, with radical `m`, and `u v ∈ I, u ∉ I → v^k ∈ I`. -/
structure IsPrimaryIdeal (R : CRing) (I m : Ideal R) : Prop where
  proper : ¬ I.mem R.one
  radical_eq : ∀ r, (∃ k : Nat, I.mem (ringPow R r k)) ↔ m.mem r
  primary_mul : ∀ u v, I.mem (R.mul u v) → ¬ I.mem u → ∃ k : Nat, I.mem (ringPow R v k)

/-- Membership in the `k`-th power `J^k` of an ideal `J` (inductive closure of `k`-fold products). -/
inductive IdealPowMem (R : CRing) (J : Ideal R) : Nat → R.carrier → Prop
  | zero_pow (r : R.carrier) : IdealPowMem R J 0 r
  | zero_mem (k : Nat) : IdealPowMem R J k R.zero
  | add_mem {k : Nat} {a b : R.carrier} :
      IdealPowMem R J k a → IdealPowMem R J k b → IdealPowMem R J k (R.add a b)
  | mul_step {k : Nat} {a b : R.carrier} :
      J.mem a → IdealPowMem R J k b → IdealPowMem R J (k + 1) (R.mul a b)

/-- Integral closure of an ideal `J` in `R`: `r ∈ \overline{J}` iff `r` satisfies a monic
equation `r^d + ∑_{k=1}^d c_k r^{d-k} = 0` with `c_k ∈ J^k` (`d ≥ 1`). -/
def IsIntegralOverIdeal (R : CRing) (J : Ideal R) (r : R.carrier) : Prop :=
  ∃ (d : Nat) (c : Fin d → R.carrier),
    0 < d ∧
    (∀ i : Fin d, IdealPowMem R J (i.val + 1) (c i)) ∧
    R.add (ringPow R r d)
      (ringSumFin R d (fun i => R.mul (c i) (ringPow R r (d - (i.val + 1))))) = R.zero

/-- The `a`-th power ideal `J^a` as an `Ideal R`. -/
def idealPowIdeal (R : CRing) (J : Ideal R) (a : Nat) : Ideal R where
  mem := IdealPowMem R J a
  zero_mem := IdealPowMem.zero_mem a
  add_mem := fun ha hb => IdealPowMem.add_mem ha hb
  mul_mem := fun r {x} hx => by
    induction hx with
    | zero_pow y => exact IdealPowMem.zero_pow (R.mul r y)
    | zero_mem k =>
      have h0 : R.mul r R.zero = R.zero := by
        have hEq : R.add (R.mul r R.zero) (R.mul r R.zero) = R.mul r R.zero := by
          rw [← R.left_distrib, R.zero_add]
        have hAdd := congrArg (R.add (R.neg (R.mul r R.zero))) hEq
        rw [← R.add_assoc, R.add_left_neg, R.zero_add] at hAdd
        exact hAdd
      rw [h0]
      exact IdealPowMem.zero_mem k
    | add_mem _ _ iha ihb =>
      rw [R.left_distrib]
      exact IdealPowMem.add_mem iha ihb
    | mul_step ha hb _ =>
      rw [← R.mul_assoc]
      exact IdealPowMem.mul_step (J.mul_mem r ha) hb

/-! ### Part 2: Graded Subrings, Veronese Subalgebras, and Degree-0 Homogeneous Localizations -/

/-- An `ℕ`-graded subring `S = ⨁_{n ≥ 0} S_n` inside an ambient commutative ring `A`. -/
structure GradedSubring (A : CRing) where
  mem : Nat → A.carrier → Prop
  zero_mem : ∀ n, mem n A.zero
  one_mem : mem 0 A.one
  add_mem : ∀ {n a b}, mem n a → mem n b → mem n (A.add a b)
  neg_mem : ∀ {n a}, mem n a → mem n (A.neg a)
  mul_mem : ∀ {m n a b}, mem m a → mem n b → mem (m + n) (A.mul a b)

/-- The `a`-th Veronese subalgebra `S^{(a)}_n = S_{n * a}`. -/
def veronese {A : CRing} (S : GradedSubring A) (a : Nat) : GradedSubring A where
  mem := fun n x => S.mem (n * a) x
  zero_mem := fun n => S.zero_mem (n * a)
  one_mem := by
    have h0 : 0 * a = 0 := Nat.zero_mul a
    rw [h0]
    exact S.one_mem
  add_mem := fun ha hb => S.add_mem ha hb
  neg_mem := fun ha => S.neg_mem ha
  mul_mem := fun {m n _ _} ha hb => by
    have hEq : m * a + n * a = (m + n) * a := (Nat.add_mul m n a).symm
    rw [← hEq]
    exact S.mul_mem ha hb

/-- Elements of the degree-`0` homogeneous localization `(S[g^{-1}])_0` for `g ∈ S_d`,
represented as formal fractions `num / g^k` with `num ∈ S_{k * d}`. -/
structure HomogFrac {A : CRing} (S : GradedSubring A) (d : Nat) (g : A.carrier) where
  exp : Nat
  num : A.carrier
  num_mem : S.mem (exp * d) num

/-- Equivalence relation on `(S[g^{-1}])_0`: `x1 / g^{k1} ~ x2 / g^{k2}` iff
`g^m * (x1 * g^{k2}) = g^m * (x2 * g^{k1})` for some `m`. -/
def HomogFracEq {A : CRing} {S : GradedSubring A} {d : Nat} {g : A.carrier}
    (u v : HomogFrac S d g) : Prop :=
  ∃ m : Nat,
    A.mul (ringPow A g m) (A.mul u.num (ringPow A g v.exp)) =
      A.mul (ringPow A g m) (A.mul v.num (ringPow A g u.exp))

/-- Zero in `(S[g^{-1}])_0`. -/
def hfracZero {A : CRing} (S : GradedSubring A) (d : Nat) (g : A.carrier) : HomogFrac S d g where
  exp := 0
  num := A.zero
  num_mem := S.zero_mem (0 * d)

/-- One in `(S[g^{-1}])_0`. -/
def hfracOne {A : CRing} (S : GradedSubring A) (d : Nat) (g : A.carrier) : HomogFrac S d g where
  exp := 0
  num := A.one
  num_mem := by
    have h0 : 0 * d = 0 := Nat.zero_mul d
    rw [h0]
    exact S.one_mem

/-- Addition in `(S[g^{-1}])_0`: `x1 / g^{k1} + x2 / g^{k2} = (x1 g^{k2} + x2 g^{k1}) / g^{k1 + k2}`. -/
def hfracAdd {A : CRing} {S : GradedSubring A} {d : Nat} {g : A.carrier}
    (hg : S.mem d g) (u v : HomogFrac S d g) : HomogFrac S d g where
  exp := u.exp + v.exp
  num := A.add (A.mul u.num (ringPow A g v.exp)) (A.mul v.num (ringPow A g u.exp))
  num_mem := by
    have hPow : ∀ k : Nat, S.mem (k * d) (ringPow A g k) := by
      intro k
      induction k with
      | zero =>
        have h0 : 0 * d = 0 := Nat.zero_mul d
        rw [h0]
        exact S.one_mem
      | succ k ih =>
        have hEq : d + k * d = (k + 1) * d := by rw [Nat.succ_mul, Nat.add_comm]
        rw [← hEq]
        exact S.mul_mem hg ih
    have h1 : S.mem ((u.exp + v.exp) * d) (A.mul u.num (ringPow A g v.exp)) := by
      have hEq : u.exp * d + v.exp * d = (u.exp + v.exp) * d := (Nat.add_mul u.exp v.exp d).symm
      rw [← hEq]
      exact S.mul_mem u.num_mem (hPow v.exp)
    have h2 : S.mem ((u.exp + v.exp) * d) (A.mul v.num (ringPow A g u.exp)) := by
      have hEq : v.exp * d + u.exp * d = (u.exp + v.exp) * d := by
        rw [Nat.add_comm, ← Nat.add_mul]
      rw [← hEq]
      exact S.mul_mem v.num_mem (hPow u.exp)
    exact S.add_mem h1 h2

/-- Multiplication in `(S[g^{-1}])_0`: `(x1 / g^{k1}) * (x2 / g^{k2}) = (x1 x2) / g^{k1 + k2}`. -/
def hfracMul {A : CRing} {S : GradedSubring A} {d : Nat} {g : A.carrier}
    (u v : HomogFrac S d g) : HomogFrac S d g where
  exp := u.exp + v.exp
  num := A.mul u.num v.num
  num_mem := by
    have hEq : u.exp * d + v.exp * d = (u.exp + v.exp) * d := (Nat.add_mul u.exp v.exp d).symm
    rw [← hEq]
    exact S.mul_mem u.num_mem v.num_mem

/-- Ring isomorphism between two degree-`0` homogeneous localizations up to `HomogFracEq`. -/
structure HomogLocIso {A : CRing} {S1 S2 : GradedSubring A} {d1 d2 : Nat}
    {g1 g2 : A.carrier} (hg1 : S1.mem d1 g1) (hg2 : S2.mem d2 g2) where
  toFun : HomogFrac S1 d1 g1 → HomogFrac S2 d2 g2
  invFun : HomogFrac S2 d2 g2 → HomogFrac S1 d1 g1
  toFun_congr : ∀ {u v}, HomogFracEq u v → HomogFracEq (toFun u) (toFun v)
  invFun_congr : ∀ {u v}, HomogFracEq u v → HomogFracEq (invFun u) (invFun v)
  map_zero : HomogFracEq (toFun (hfracZero S1 d1 g1)) (hfracZero S2 d2 g2)
  map_one : HomogFracEq (toFun (hfracOne S1 d1 g1)) (hfracOne S2 d2 g2)
  map_add : ∀ u v, HomogFracEq (toFun (hfracAdd hg1 u v)) (hfracAdd hg2 (toFun u) (toFun v))
  map_mul : ∀ u v, HomogFracEq (toFun (hfracMul u v)) (hfracMul (toFun u) (toFun v))
  left_inv : ∀ u, HomogFracEq (invFun (toFun u)) u
  right_inv : ∀ v, HomogFracEq (toFun (invFun v)) v

/-- A graded subring `S` whose `a`-th Veronese subalgebra is generated in degree `1` by `S_a`
coincides with the Rees algebra `Rees(I)` where `I = S_a`, i.e., `S_{n * a} = (S_a)^n` for all `n`. -/
def VeroneseGeneratedInDegOne {A : CRing} (S T : GradedSubring A) (a : Nat) : Prop :=
  ∀ n x, (veronese S a).mem n x ↔ T.mem n x

/-! ### Part 3: Concrete Surface Singularity `X : z^2 = x^4 + y^4` over `F_3` -/

/-- The finite field `F_3 = {0, 1, 2}`. -/
inductive F3 : Type
  | z0 | z1 | z2
  deriving DecidableEq

/-- Addition in `F_3`. -/
def f3Add : F3 → F3 → F3
  | .z0, b => b
  | a, .z0 => a
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

/-- Multiplication in `F_3`. -/
def f3Mul : F3 → F3 → F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, b => b
  | a, .z1 => a
  | .z2, .z2 => .z1

/-- Finite `F_3`-sum over `0 ≤ r < N`. -/
def f3SumNat : Nat → (Nat → F3) → F3
  | 0, _ => .z0
  | n + 1, g => f3Add (f3SumNat n g) (g n)

/-- Concrete 2-variable polynomial ring `F_3[x, y]` with explicit degree bound. -/
structure Poly2 where
  bound : Nat
  coeff : Nat → Nat → F3
  vanish : ∀ i j, bound < i ∨ bound < j → coeff i j = .z0

/-- Pointwise equality of 2-variable polynomials over `F_3`. -/
def Poly2Eq (p q : Poly2) : Prop :=
  ∀ i j, p.coeff i j = q.coeff i j

/-- Zero polynomial in `F_3[x, y]`. -/
def p2Zero : Poly2 where
  bound := 0
  coeff := fun _ _ => .z0
  vanish := fun _ _ _ => rfl

/-- Constant polynomial `c` in `F_3[x, y]`. -/
def p2Const (c : F3) : Poly2 where
  bound := 0
  coeff := fun i j => if i = 0 ∧ j = 0 then c else .z0
  vanish := fun i j h => by
    cases h with
    | inl hi =>
      have hne : ¬ (i = 0 ∧ j = 0) := fun h0 => Nat.not_lt_zero 0 (h0.1 ▸ hi)
      exact if_neg hne
    | inr hj =>
      have hne : ¬ (i = 0 ∧ j = 0) := fun h0 => Nat.not_lt_zero 0 (h0.2 ▸ hj)
      exact if_neg hne

/-- Monomial `x^a y^b` in `F_3[x, y]`. -/
def p2Mono (a b : Nat) : Poly2 where
  bound := a + b
  coeff := fun i j => if i = a ∧ j = b then .z1 else .z0
  vanish := fun i j h => by
    cases h with
    | inl hi =>
      have hne : ¬ (i = a ∧ j = b) := fun h0 =>
        Nat.not_lt_of_ge (Nat.le_add_right a b) (h0.1 ▸ hi)
      exact if_neg hne
    | inr hj =>
      have hne : ¬ (i = a ∧ j = b) := fun h0 =>
        Nat.not_lt_of_ge (Nat.le_add_left b a) (h0.2 ▸ hj)
      exact if_neg hne

/-- Addition in `F_3[x, y]`. -/
def p2Add (p q : Poly2) : Poly2 where
  bound := p.bound + q.bound
  coeff := fun i j => f3Add (p.coeff i j) (q.coeff i j)
  vanish := fun i j h => by
    have hp : p.coeff i j = .z0 := by
      apply p.vanish
      cases h with
      | inl hi => exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hi)
      | inr hj => exact Or.inr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hj)
    have hq : q.coeff i j = .z0 := by
      apply q.vanish
      cases h with
      | inl hi => exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hi)
      | inr hj => exact Or.inr (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hj)
    rw [hp, hq]
    rfl

/-- Convolution multiplication in `F_3[x, y]`. -/
def p2Mul (p q : Poly2) : Poly2 where
  bound := p.bound + q.bound
  coeff := fun i j =>
    f3SumNat (p.bound + 1) (fun a =>
      f3SumNat (p.bound + 1) (fun b =>
        if a ≤ i ∧ b ≤ j then f3Mul (p.coeff a b) (q.coeff (i - a) (j - b)) else .z0))
  vanish := fun i j h => by
    have hSumZero : ∀ (N : Nat) (g : Nat → F3), (∀ r, r < N → g r = .z0) → f3SumNat N g = .z0 := by
      intro N g hg
      induction N with
      | zero => rfl
      | succ n ih =>
        change f3Add (f3SumNat n g) (g n) = .z0
        rw [ih (fun r hr => hg r (Nat.lt_succ_of_lt hr)), hg n (Nat.lt_succ_self n)]
        rfl
    apply hSumZero
    intro a ha
    apply hSumZero
    intro b hb
    by_cases hle : a ≤ i ∧ b ≤ j
    · rw [if_pos hle]
      have ha' : a ≤ p.bound := Nat.le_of_lt_succ ha
      have hb' : b ≤ p.bound := Nat.le_of_lt_succ hb
      have hq : q.coeff (i - a) (j - b) = .z0 := by
        apply q.vanish
        cases h with
        | inl hi =>
          refine Or.inl ?_
          have h1 : q.bound + a < i :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_left ha' q.bound) (Nat.add_comm p.bound q.bound ▸ hi)
          exact Nat.lt_sub_of_add_lt h1
        | inr hj =>
          refine Or.inr ?_
          have h1 : q.bound + b < j :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_left hb' q.bound) (Nat.add_comm p.bound q.bound ▸ hj)
          exact Nat.lt_sub_of_add_lt h1
      rw [hq]
      cases p.coeff a b <;> rfl
    · exact if_neg hle

/-- Quadratic extension ring `F_3[x, y][w] / (w^2 - D)` represented in unique normal form `p + q w`. -/
structure QuadExt (D : Poly2) where
  p : Poly2
  q : Poly2

/-- Pointwise equality in `F_3[x, y][w] / (w^2 - D)`. -/
def QuadExtEq {D : Poly2} (u v : QuadExt D) : Prop :=
  Poly2Eq u.p v.p ∧ Poly2Eq u.q v.q

/-- Zero in `QuadExt D`. -/
def qeZero (D : Poly2) : QuadExt D := ⟨p2Zero, p2Zero⟩

/-- One in `QuadExt D`. -/
def qeOne (D : Poly2) : QuadExt D := ⟨p2Const .z1, p2Zero⟩

/-- Addition in `QuadExt D`. -/
def qeAdd {D : Poly2} (u v : QuadExt D) : QuadExt D :=
  ⟨p2Add u.p v.p, p2Add u.q v.q⟩

/-- Multiplication in `QuadExt D`: `(p1 + q1 w)(p2 + q2 w) = (p1 p2 + q1 q2 D) + (p1 q2 + q1 p2) w`. -/
def qeMul {D : Poly2} (u v : QuadExt D) : QuadExt D :=
  ⟨p2Add (p2Mul u.p v.p) (p2Mul (p2Mul u.q v.q) D),
   p2Add (p2Mul u.p v.q) (p2Mul u.q v.p)⟩

/-- Discriminant `D_X = x^4 + y^4` for the surface singularity `X : z^2 = x^4 + y^4`. -/
def discX : Poly2 := p2Add (p2Mono 4 0) (p2Mono 0 4)

/-- Discriminant `D_chart = x^2 (1 + y_1^4)` for the `x`-chart of `Y = Bl_m(X)`. -/
def discBlowupChart : Poly2 := p2Add (p2Mono 2 0) (p2Mono 2 4)

/-- Discriminant `D_norm = 1 + y_1^4` for the `x^2`-chart of `Y^ν = Bl_{\overline{m^2}}(X)`. -/
def discNormChart : Poly2 := p2Add (p2Const .z1) (p2Mono 0 4)

/-- The generator `z = (0, 1)` in `R_X = F_3[x, y, z] / (z^2 - x^4 - y^4)`. -/
def elemZ : QuadExt discX := ⟨p2Zero, p2Const .z1⟩

/-- Membership in `m_X = (x, y, z)` in `R_X`: constant term of `p` vanishes. -/
def inMaxIdealX (u : QuadExt discX) : Prop :=
  u.p.coeff 0 0 = .z0

/-- Membership in `m_X^2 = (x^2, xy, y^2, xz, yz, z^2)` in `R_X`:
`p` vanishes to order `≥ 2` at `(0, 0)` and `q` vanishes at `(0, 0)`. -/
def inMaxIdealXSq (u : QuadExt discX) : Prop :=
  u.p.coeff 0 0 = .z0 ∧ u.p.coeff 1 0 = .z0 ∧ u.p.coeff 0 1 = .z0 ∧ u.q.coeff 0 0 = .z0

/-- Membership in `m_X^4` (sufficient condition: `p` vanishes to order `≥ 4` and `q` to order `≥ 3`). -/
def inMaxIdealX4 (u : QuadExt discX) : Prop :=
  (∀ i j, i + j < 4 → u.p.coeff i j = .z0) ∧
  (∀ i j, i + j < 3 → u.q.coeff i j = .z0)

/-- Canonical birational chart map `ι : A_x → A^ν_{x^2}`, sending `p + q z_1 ↦ p + (x q) u`
(corresponding to `z_1 = x u`). -/
def chartMap (a : QuadExt discBlowupChart) : QuadExt discNormChart :=
  ⟨a.p, p2Mul (p2Mono 1 0) a.q⟩

/-- The element `x` in the `x`-chart `A_x`. -/
def chartX : QuadExt discBlowupChart := ⟨p2Mono 1 0, p2Zero⟩

/-- The element `z_1` in the `x`-chart `A_x`. -/
def chartZ1 : QuadExt discBlowupChart := ⟨p2Zero, p2Const .z1⟩

/-- The element `1 + y_1^4` in the `x`-chart `A_x`. -/
def chartOnePlusY4 : QuadExt discBlowupChart := ⟨discNormChart, p2Zero⟩

/-- The integral element `u = z_1 / x = (0, 1)` in the normalized chart `A^ν_{x^2}`. -/
def normU : QuadExt discNormChart := ⟨p2Zero, p2Const .z1⟩

/-- Main theorem of MO-222450:
1. **Q1 (`m`-primary ideal)**:
   - For any commutative ring `R`, maximal ideal `m`, `a ≥ 1`, and ideal `I` with
     `m^a ⊆ I ⊆ m`, `I` is `m`-primary and not contained in any prime ideal `p`
     distinct from `m` (i.e., `Supp(R/I) = {m}`).
   - For any `a ≥ 1`, the integral closure `\overline{m^a}` satisfies
     `m^a ⊆ \overline{m^a} ⊆ m`; hence every ideal `I` with `m^a ⊆ I ⊆ \overline{m^a}`
     (in particular `I = f_* O_{Y^ν}(-a E')`) is `m`-primary.
2. **Q2 (Positive: `Bl_I(X) ≅ Y^ν`)**:
   - For every `ℕ`-graded subring `S` of `A`, every `a ≥ 1`, and every homogeneous
     `g ∈ S_d` (`d ≥ 1`), the degree-`0` localization `(S[g^{-1}])_0` is canonically
     ring-isomorphic to `(S^{(a)}[(g^a)^{-1}])_0`.
   - If `S^{(a)}` is generated in degree `1` by `I = S_a` (so `S^{(a)} = T = Rees(I)`),
     then `(S[g^{-1}])_0 ≅ (T[(g^a)^{-1}])_0` on every homogeneous chart, identifying
     `Bl_I(X)` with the normalized blowup `Y^ν`.
3. **Q2 (Sharp separation: `Bl_I(X) = Y^ν ≠ Y` in general)**:
   - On the surface singularity `X : z^2 = x^4 + y^4` over `F_3`, `z ∈ m_X \ m_X^2`
     while `z^2 ∈ m_X^4`, so `z ∈ \overline{m_X^2} \ m_X^2`.
   - The birational chart map `ι : A_x → A^ν_{x^2}` from the `x`-chart of `Y = Bl_{m_X}(X)`
     to the `x^2`-chart of `Y^ν = Bl_{\overline{m_X^2}}(X)` is an injective ring homomorphism
     (preserving `0, 1, +, *`), and `u = z_1 / x ∈ A^ν_{x^2}` satisfies `ι(x) * u = ι(z_1)`
     and `u^2 = ι(1 + y_1^4)` (integral of degree `2` over `A_x`), yet `u ∉ im(ι)`,
     proving `A_x` is not integrally closed and `Y^ν ≇ Y`. -/
theorem main :
    -- Part 1a: Sandwich criterion for m-primary ideals and support {m}
    (∀ (R : CRing) (m I : Ideal R) (a : Nat),
      IsMaximalIdeal R m → 0 < a →
      (∀ r, m.mem r → I.mem (ringPow R r a)) →
      (∀ r, I.mem r → m.mem r) →
      IsPrimaryIdeal R I m ∧
      (∀ (p : Ideal R), IsPrimeIdeal R p → (∃ t, m.mem t ∧ ¬ p.mem t) → ∃ s, I.mem s ∧ ¬ p.mem s)) ∧
    -- Part 1b: Integral closure of m^a satisfies m^a ⊆ \overline{m^a} ⊆ m, so I with m^a ⊆ I ⊆ \overline{m^a} is m-primary
    (∀ (R : CRing) (m : Ideal R) (a : Nat),
      IsMaximalIdeal R m → 0 < a →
      (∀ r, IdealPowMem R m a r → IsIntegralOverIdeal R (idealPowIdeal R m a) r) ∧
      (∀ r, IsIntegralOverIdeal R (idealPowIdeal R m a) r → m.mem r) ∧
      (∀ I : Ideal R,
        (∀ r, IdealPowMem R m a r → I.mem r) →
        (∀ r, I.mem r → IsIntegralOverIdeal R (idealPowIdeal R m a) r) →
        IsPrimaryIdeal R I m)) ∧
    -- Part 2a: Canonical Veronese Proj chart isomorphism (S[g^{-1}])_0 ≅ (S^{(a)}[(g^a)^{-1}])_0
    (∀ (A : CRing) (S : GradedSubring A) (a d : Nat) (g : A.carrier)
      (ha : 0 < a) (hg : S.mem d g),
      ∃ hga : (veronese S a).mem d (ringPow A g a),
        Nonempty (HomogLocIso hg hga)) ∧
    -- Part 2b: When S^{(a)} = T = Rees(I), charts of Bl_I(X) are canonically isomorphic to charts of Y^ν
    (∀ (A : CRing) (S T : GradedSubring A) (a d : Nat) (g : A.carrier)
      (ha : 0 < a) (hg : S.mem d g),
      VeroneseGeneratedInDegOne S T a →
      ∃ hga : T.mem d (ringPow A g a),
        Nonempty (HomogLocIso hg hga)) ∧
    -- Part 3: Concrete surface singularity X : z^2 = x^4 + y^4 over F_3 showing Y^ν ≇ Y
    ((inMaxIdealX elemZ ∧ ¬ inMaxIdealXSq elemZ ∧ inMaxIdealX4 (qeMul elemZ elemZ)) ∧
     QuadExtEq (chartMap (qeZero discBlowupChart)) (qeZero discNormChart) ∧
     QuadExtEq (chartMap (qeOne discBlowupChart)) (qeOne discNormChart) ∧
     (∀ a b, QuadExtEq (chartMap (qeAdd a b)) (qeAdd (chartMap a) (chartMap b))) ∧
     (∀ a b, QuadExtEq (chartMap (qeMul a b)) (qeMul (chartMap a) (chartMap b))) ∧
     (∀ a b, QuadExtEq (chartMap a) (chartMap b) → QuadExtEq a b) ∧
     QuadExtEq (qeMul (chartMap chartX) normU) (chartMap chartZ1) ∧
     QuadExtEq (qeMul normU normU) (chartMap chartOnePlusY4) ∧
     (¬ ∃ a : QuadExt discBlowupChart, QuadExtEq (chartMap a) normU)) := by
  sorry

end OMA.S_mo_222450
