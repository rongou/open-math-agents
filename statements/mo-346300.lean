import Mathlib.Algebra.Ring.Defs

/-!
# MathOverflow 346300: The Limit of a Deformation of the Ring Structure on ℂ[G]

Let $G$ be a complex semisimple (or reductive) Lie group with dominant weight monoid $\Lambda^+$
and irreducible representations $V_\lambda$ ($\lambda \in \Lambda^+$). Via Peter–Weyl,
$\mathbb{C}[G] \cong \bigoplus_{\lambda \in \Lambda^+} \operatorname{End}(V_\lambda)$ with
multiplication $f_\lambda \cdot f_\mu = \sum_{\nu \le \lambda + \mu} p^\nu_{\lambda,\mu}(f_\lambda \otimes f_\mu)$.
Choosing a strictly dominant element $X \in \mathfrak{t}$ ($\langle X, \alpha \rangle > 0$ for all
positive roots $\alpha$) and setting $q = e^{-t}$, the deformed product is
$$f_\lambda \cdot_q f_\mu := \sum_{\nu \le \lambda + \mu} q^{\langle X, \lambda + \mu - \nu \rangle} p^\nu_{\lambda,\mu}(f_\lambda \otimes f_\mu).$$

This formalization establishes, over an arbitrary commutative ring $R$:
1. **Deformation family $\cdot_q$ on any weight-decomposed algebra**: for every $q \in R$,
   $\cdot_q$ is associative, unital, and (when $\cdot_1$ is) commutative; at $q = 1$ it recovers
   the original product $\cdot$.
2. **Isomorphism for all units $u \in R^\times$ (finite $t \in \mathbb{C}$)**: the weight-scaling
   map $\Phi_u(f_\lambda) = u^{\chi(\lambda)} f_\lambda$ is an explicit $R$-algebra isomorphism
   $(A, \cdot_u) \xrightarrow{\sim} (A, \cdot_1)$ with inverse $\Phi_{u^{-1}}$.
3. **Exact limit at $q = 0$ ($\operatorname{Re}(t) \to +\infty$, the Vinberg / asymptotic cone
   ring)**: $\cdot_0$ retains precisely the highest-weight component $p^{\lambda+\mu}_{\lambda,\mu}$
   and annihilates all lower-weight components $\nu \neq \lambda + \mu$, yielding a strictly
   $\Lambda$-graded algebra.
4. **Explicit $\mathrm{SL}_2$ Vinberg degeneration and Segre cone $\operatorname{Spec}(A_0) \cong
   (\mathrm{SL}_2 /\!/ N \times \mathrm{SL}_2 /\!/ N^-) /\!/ T$**: the deformed coordinate ring
   $R[a,b,c,d]/(ad - bc - q^2)$ has canonical basis `SL2Basis` with degree-$n$ rank $(n+1)^2$
   (in particular $9 < 10 = \binom{5}{2}$ in degree $2$), satisfies $a \cdot_q d - b \cdot_q c = q^2$,
   its $q = 0$ limit monoid is canonically isomorphic to the $T$-invariant Segre monoid
   $\{(e_1,e_2,f_1,f_2) : e_1 + e_2 = f_1 + f_2\}$, and $\operatorname{Spec}(A_0)$ is singular at
   the origin while $\operatorname{Spec}(A_1)$ is nonsingular over every nontrivial ring.
-/

namespace OMA.S_mo_346300

/-! ## Section 1: Lightweight R-Modules and Weight-Decomposed Algebras -/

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

/-- A commutative monoid of dominant weights equipped with an additive height `chi : Λ → Nat`
representing `⟨X, ·⟩` for a strictly dominant coweight `X`. -/
structure WeightMonoid where
  Λ : Type
  zero : Λ
  add : Λ → Λ → Λ
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  chi : Λ → Nat
  chi_zero : chi zero = 0
  chi_add : ∀ a b, chi (add a b) = chi a + chi b

/-- Formal finite sums of homogeneous elements in `⨁_{λ ∈ Λ} V λ`. -/
abbrev HomSum (W : WeightMonoid) {R : Type} [CommRing R] (V : W.Λ → RMod R) : Type :=
  List (Σ lam : W.Λ, (V lam).carrier)

/-- Componentwise evaluation of a formal homogeneous sum at a target weight `ω`. -/
def evalAt {W : WeightMonoid} {R : Type} [CommRing R] [DecidableEq W.Λ]
    {V : W.Λ → RMod R} (ω : W.Λ) (x : HomSum W V) : (V ω).carrier :=
  x.foldr
    (fun t acc =>
      if h : t.1 = ω then (V ω).add (h ▸ t.2) acc else acc)
    (V ω).zero

/-- A weight-decomposed associative, unital, commutative `R`-algebra `A = ⨁_{λ ∈ Λ} V λ`
whose multiplication has finite support `decomp λ μ` bounded by `chi ν ≤ chi λ + chi μ`,
with `ν = λ + μ` as the unique top-weight summand. -/
structure WeightDecompAlg (W : WeightMonoid) (R : Type) [CommRing R] [DecidableEq W.Λ] where
  V : W.Λ → RMod R
  decomp : W.Λ → W.Λ → List W.Λ
  proj : ∀ (lam mu nu : W.Λ), (V lam).carrier → (V mu).carrier → (V nu).carrier
  proj_add_left : ∀ lam mu nu x₁ x₂ y,
    proj lam mu nu ((V lam).add x₁ x₂) y = (V nu).add (proj lam mu nu x₁ y) (proj lam mu nu x₂ y)
  proj_add_right : ∀ lam mu nu x y₁ y₂,
    proj lam mu nu x ((V mu).add y₁ y₂) = (V nu).add (proj lam mu nu x y₁) (proj lam mu nu x y₂)
  proj_smul_left : ∀ lam mu nu r x y,
    proj lam mu nu ((V lam).smul r x) y = (V nu).smul r (proj lam mu nu x y)
  proj_smul_right : ∀ lam mu nu r x y,
    proj lam mu nu x ((V mu).smul r y) = (V nu).smul r (proj lam mu nu x y)
  chi_le : ∀ lam mu nu, nu ∈ decomp lam mu → W.chi nu ≤ W.chi lam + W.chi mu
  top_unique : ∀ lam mu nu, nu ∈ decomp lam mu → W.chi nu = W.chi lam + W.chi mu → nu = W.add lam mu
  top_count : ∀ lam mu, (decomp lam mu).count (W.add lam mu) = 1
  one : (V W.zero).carrier
  decomp_zero_left : ∀ lam, decomp W.zero lam = [lam]
  decomp_zero_right : ∀ lam, decomp lam W.zero = [lam]
  proj_one_left : ∀ lam x, proj W.zero lam lam one x = x
  proj_one_right : ∀ lam x, proj lam W.zero lam x one = x
  mul_assoc_hom : ∀ lam mu rho ω (f : (V lam).carrier) (g : (V mu).carrier) (h : (V rho).carrier),
    evalAt ω ((decomp lam mu).flatMap (fun nu =>
      (decomp nu rho).map (fun tau => ⟨tau, proj nu rho tau (proj lam mu nu f g) h⟩))) =
    evalAt ω ((decomp mu rho).flatMap (fun nu =>
      (decomp lam nu).map (fun tau => ⟨tau, proj lam nu tau f (proj mu rho nu g h)⟩)))
  mul_comm_hom : ∀ lam mu ω (f : (V lam).carrier) (g : (V mu).carrier),
    evalAt ω ((decomp lam mu).map (fun nu => ⟨nu, proj lam mu nu f g⟩)) =
    evalAt ω ((decomp mu lam).map (fun nu => ⟨nu, proj mu lam nu g f⟩))

/-! ## Section 2: The q-Deformed Multiplication and Weight-Scaling Automorphism -/

/-- The `q`-deformed product of two homogeneous elements `f ∈ V lam` and `g ∈ V mu`,
scaling each weight-`ν` summand by `q^(chi lam + chi mu - chi nu)`. -/
def mulHom {W : WeightMonoid} {R : Type} [CommRing R] [DecidableEq W.Λ]
    (A : WeightDecompAlg W R) (q : R) (lam mu : W.Λ)
    (f : (A.V lam).carrier) (g : (A.V mu).carrier) : HomSum W A.V :=
  (A.decomp lam mu).map (fun nu =>
    ⟨nu, (A.V nu).smul (q ^ (W.chi lam + W.chi mu - W.chi nu)) (A.proj lam mu nu f g)⟩)

/-- The `q`-deformed multiplication extended bilinearly to formal homogeneous sums. -/
def mulSum {W : WeightMonoid} {R : Type} [CommRing R] [DecidableEq W.Λ]
    (A : WeightDecompAlg W R) (q : R) (x y : HomSum W A.V) : HomSum W A.V :=
  x.flatMap (fun tx => y.flatMap (fun ty => mulHom A q tx.1 ty.1 tx.2 ty.2))

/-- The multiplicative unit `1 ∈ V 0` viewed as a formal homogeneous sum. -/
def oneSum {W : WeightMonoid} {R : Type} [CommRing R] [DecidableEq W.Λ]
    (A : WeightDecompAlg W R) : HomSum W A.V :=
  [⟨W.zero, A.one⟩]

/-- The weight-scaling map `Φ_u(f_λ) = u^(chi λ) • f_λ` intertwining `·_u` and `·_1`. -/
def scaleSum {W : WeightMonoid} {R : Type} [CommRing R] [DecidableEq W.Λ]
    (A : WeightDecompAlg W R) (u : R) (x : HomSum W A.V) : HomSum W A.V :=
  x.map (fun t => ⟨t.1, (A.V t.1).smul (u ^ W.chi t.1) t.2⟩)

/-! ## Section 3: Explicit SL₂ Vinberg Degeneration and Segre Cone -/

/-- Canonical normal-form basis of `R[a,b,c,d] / (ad - bc - q^2)` under the Gröbner
reduction `ad → bc + q^2`:
- `aSide i j k` represents `a^(i+1) b^j c^k`,
- `dSide j k l` represents `b^j c^k d^l`. -/
inductive SL2Basis where
  | aSide (i j k : Nat) : SL2Basis
  | dSide (j k l : Nat) : SL2Basis
  deriving DecidableEq

/-- Total polynomial degree of a basis element of `SL2Basis`. -/
def SL2Basis.deg : SL2Basis → Nat
  | .aSide i j k => i + 1 + j + k
  | .dSide j k l => j + k + l

/-- Enumeration of all elements of `SL2Basis` of exact total degree `n`. -/
def sl2BasisOfDeg (n : Nat) : List SL2Basis :=
  let dPart : List SL2Basis :=
    (List.range (n + 1)).flatMap (fun j =>
      (List.range (n + 1 - j)).map (fun k => SL2Basis.dSide j k (n - j - k)))
  let aPart : List SL2Basis :=
    match n with
    | 0 => []
    | m + 1 =>
      (List.range (m + 1)).flatMap (fun i =>
        (List.range (m + 1 - i)).map (fun j => SL2Basis.aSide i j (m - i - j)))
  dPart ++ aPart

/-- Formal `R`-linear combinations of `SL2Basis` elements. -/
abbrev SL2Lin (R : Type) : Type := List (R × SL2Basis)

/-- Coefficient of a basis element `b` in a formal linear combination `x : SL2Lin R`. -/
def sl2Coeff {R : Type} [CommRing R] (x : SL2Lin R) (b : SL2Basis) : R :=
  x.foldr (fun t acc => if t.2 = b then t.1 + acc else acc) 0

/-- Reduction of the monomial `a^A b^B c^C d^D` modulo `ad = bc + q^2`. -/
def reduceSL2 {R : Type} [CommRing R] (q : R) : Nat → Nat → Nat → Nat → SL2Lin R
  | 0, B, C, D => [(1, SL2Basis.dSide B C D)]
  | A + 1, B, C, 0 => [(1, SL2Basis.aSide A B C)]
  | A + 1, B, C, D + 1 =>
      reduceSL2 q A (B + 1) (C + 1) D ++
      (reduceSL2 q A B C D).map (fun t => (q * q * t.1, t.2))

/-- Product of two `SL2Basis` elements in the `q`-deformed coordinate ring `A_q`. -/
def mulSL2Basis {R : Type} [CommRing R] (q : R) : SL2Basis → SL2Basis → SL2Lin R
  | .aSide i₁ j₁ k₁, .aSide i₂ j₂ k₂ => reduceSL2 q (i₁ + i₂ + 2) (j₁ + j₂) (k₁ + k₂) 0
  | .aSide i₁ j₁ k₁, .dSide j₂ k₂ l₂ => reduceSL2 q (i₁ + 1) (j₁ + j₂) (k₁ + k₂) l₂
  | .dSide j₁ k₁ l₁, .aSide i₂ j₂ k₂ => reduceSL2 q (i₂ + 1) (j₁ + j₂) (k₁ + k₂) l₁
  | .dSide j₁ k₁ l₁, .dSide j₂ k₂ l₂ => reduceSL2 q 0 (j₁ + j₂) (k₁ + k₂) (l₁ + l₂)

/-- The `q`-deformed multiplication on `SL2Lin R`. -/
def mulSL2 {R : Type} [CommRing R] (q : R) (x y : SL2Lin R) : SL2Lin R :=
  x.flatMap (fun tx => y.flatMap (fun ty =>
    (mulSL2Basis q tx.2 ty.2).map (fun t => (tx.1 * ty.1 * t.1, t.2))))

/-- The four matrix-entry generators `a, b, c, d` and unit `1` in `SL2Lin R`. -/
def genA (R : Type) [One R] : SL2Lin R := [(1, SL2Basis.aSide 0 0 0)]
def genB (R : Type) [One R] : SL2Lin R := [(1, SL2Basis.dSide 1 0 0)]
def genC (R : Type) [One R] : SL2Lin R := [(1, SL2Basis.dSide 0 1 0)]
def genD (R : Type) [One R] : SL2Lin R := [(1, SL2Basis.dSide 0 0 1)]
def genOne (R : Type) [One R] : SL2Lin R := [(1, SL2Basis.dSide 0 0 0)]

/-- Monoid of `T`-invariant monomials `x₁^e₁ x₂^e₂ y₁^f₁ y₂^f₂` (`e₁ + e₂ = f₁ + f₂`)
spanning the coordinate ring of the Segre / Vinberg cone `(SL₂//N × SL₂//N⁻)//T`. -/
structure SegreMon where
  e1 : Nat
  e2 : Nat
  f1 : Nat
  f2 : Nat
  bal : e1 + e2 = f1 + f2

/-- Multiplication of `T`-invariant Segre monomials (componentwise exponent addition). -/
def SegreMon.mul (m₁ m₂ : SegreMon) : SegreMon where
  e1 := m₁.e1 + m₂.e1
  e2 := m₁.e2 + m₂.e2
  f1 := m₁.f1 + m₂.f1
  f2 := m₁.f2 + m₂.f2
  bal := by
    have h₁ := m₁.bal
    have h₂ := m₂.bal
    omega

/-- The Segre map `a ↦ x₁y₁, b ↦ x₁y₂, c ↦ x₂y₁, d ↦ x₂y₂` on `SL2Basis`. -/
def sl2ToSegre : SL2Basis → SegreMon
  | .aSide i j k =>
      ⟨i + 1 + j, k, i + 1 + k, j, by omega⟩
  | .dSide j k l =>
      ⟨j, k + l, k, j + l, by omega⟩

/-- The `q = 0` limit product on `SL2Basis` (reducing `ad ↦ bc` with zero lower-degree term). -/
def mulSL2Limit (b₁ b₂ : SL2Basis) : SL2Basis :=
  let (A, B, C, D) :=
    match b₁, b₂ with
    | .aSide i₁ j₁ k₁, .aSide i₂ j₂ k₂ => (i₁ + i₂ + 2, j₁ + j₂, k₁ + k₂, 0)
    | .aSide i₁ j₁ k₁, .dSide j₂ k₂ l₂ => (i₁ + 1, j₁ + j₂, k₁ + k₂, l₂)
    | .dSide j₁ k₁ l₁, .aSide i₂ j₂ k₂ => (i₂ + 1, j₁ + j₂, k₁ + k₂, l₁)
    | .dSide j₁ k₁ l₁, .dSide j₂ k₂ l₂ => (0, j₁ + j₂, k₁ + k₂, l₁ + l₂)
  if D < A then
    SL2Basis.aSide (A - D - 1) (B + D) (C + D)
  else
    SL2Basis.dSide (B + A) (C + A) (D - A)

/-- Defining equation `F_q(a,b,c,d) = ad - bc - q^2` of the deformed quadric `Spec(A_q)`. -/
def sl2Eq {R : Type} [CommRing R] (q a b c d : R) : R :=
  a * d - b * c - q * q

/-- Jacobian gradient `(∂_a F_q, ∂_b F_q, ∂_c F_q, ∂_d F_q) = (d, -c, -b, a)` of `F_q`. -/
def sl2Grad {R : Type} [CommRing R] (a b c d : R) : R × R × R × R :=
  (d, -c, -b, a)

/-! ## Section 4: Main Theorem -/

/-- Complete formalization of MathOverflow 346300:
1. For every weight-decomposed commutative algebra `A = ⨁_{λ ∈ Λ} V λ` and every `q ∈ R`,
   the `q`-deformed multiplication `mulSum A q` is associative, commutative, and unital,
   and agrees with `mulSum A 1` at `q = 1`.
2. For every unit `u ∈ R` (`u * uInv = 1`), the weight-scaling map `scaleSum A u` is an
   `R`-algebra isomorphism from `(A, ·_u)` to `(A, ·_1)` with inverse `scaleSum A uInv`.
3. At `q = 0` (`Re(t) → +∞`), `mulHom A 0` retains precisely the highest-weight Cartan
   product `A.proj lam mu (W.add lam mu) f g` and vanishes at every `ω ≠ W.add lam mu`.
4. Explicit `SL₂` Vinberg degeneration:
   - `sl2BasisOfDeg n` has length `(n + 1)^2` and every element has degree `n`
     (in particular degree-2 rank is `9 < 10 = dim Sym²(End(V₁))`);
   - the `q`-deformed relation `a ·_q d - b ·_q c = q^2 · 1` holds coefficientwise;
   - at `q = 0`, `mulSL2Basis 0 b₁ b₂` has the exact coefficient of `mulSL2Limit b₁ b₂`, and
     `sl2ToSegre` is a monoid isomorphism from `(SL2Basis, mulSL2Limit)` to `(SegreMon, SegreMon.mul)`;
   - `Spec(A_0)` is singular at `(0,0,0,0)` whereas `Spec(A_1)` has no singular point over any
     nontrivial ring (`(1 : R) ≠ 0`). -/
theorem main :
    (∀ (W : WeightMonoid) (R : Type) [CommRing R] [DecidableEq W.Λ]
        (A : WeightDecompAlg W R) (q : R),
      (∀ (x y z : HomSum W A.V) (ω : W.Λ),
        evalAt ω (mulSum A q (mulSum A q x y) z) =
          evalAt ω (mulSum A q x (mulSum A q y z))) ∧
      (∀ (x y : HomSum W A.V) (ω : W.Λ),
        evalAt ω (mulSum A q x y) = evalAt ω (mulSum A q y x)) ∧
      (∀ (x : HomSum W A.V) (ω : W.Λ),
        evalAt ω (mulSum A q (oneSum A) x) = evalAt ω x ∧
        evalAt ω (mulSum A q x (oneSum A)) = evalAt ω x)) ∧
    (∀ (W : WeightMonoid) (R : Type) [CommRing R] [DecidableEq W.Λ]
        (A : WeightDecompAlg W R) (u uInv : R),
      u * uInv = 1 →
      (∀ (x y : HomSum W A.V) (ω : W.Λ),
        evalAt ω (scaleSum A u (mulSum A u x y)) =
          evalAt ω (mulSum A 1 (scaleSum A u x) (scaleSum A u y))) ∧
      (∀ (x : HomSum W A.V) (ω : W.Λ),
        evalAt ω (scaleSum A uInv (scaleSum A u x)) = evalAt ω x ∧
        evalAt ω (scaleSum A u (scaleSum A uInv x)) = evalAt ω x)) ∧
    (∀ (W : WeightMonoid) (R : Type) [CommRing R] [DecidableEq W.Λ]
        (A : WeightDecompAlg W R) (lam mu : W.Λ)
        (f : (A.V lam).carrier) (g : (A.V mu).carrier),
      evalAt (W.add lam mu) (mulHom A 0 lam mu f g) = A.proj lam mu (W.add lam mu) f g ∧
      ∀ ω : W.Λ, ω ≠ W.add lam mu → evalAt ω (mulHom A 0 lam mu f g) = (A.V ω).zero) ∧
    ((∀ n : Nat,
        (sl2BasisOfDeg n).length = (n + 1) * (n + 1) ∧
        ∀ b ∈ sl2BasisOfDeg n, b.deg = n) ∧
     (∀ (R : Type) [CommRing R] (q : R) (b : SL2Basis),
        sl2Coeff (mulSL2 q (genA R) (genD R)) b - sl2Coeff (mulSL2 q (genB R) (genC R)) b =
          q * q * sl2Coeff (genOne R) b) ∧
     (∀ (R : Type) [CommRing R] (b₁ b₂ b : SL2Basis),
        sl2Coeff (mulSL2Basis (R := R) 0 b₁ b₂) b = if mulSL2Limit b₁ b₂ = b then 1 else 0) ∧
     (∃ segreToSL2 : SegreMon → SL2Basis,
        (∀ b, segreToSL2 (sl2ToSegre b) = b) ∧
        (∀ m, sl2ToSegre (segreToSL2 m) = m) ∧
        (∀ b₁ b₂, sl2ToSegre (mulSL2Limit b₁ b₂) = (sl2ToSegre b₁).mul (sl2ToSegre b₂))) ∧
     (∀ (R : Type) [CommRing R],
        (sl2Eq (0 : R) 0 0 0 0 = 0 ∧ sl2Grad (0 : R) 0 0 0 = (0, 0, 0, 0)) ∧
        ((1 : R) ≠ 0 → ∀ a b c d : R, sl2Eq 1 a b c d = 0 → sl2Grad a b c d ≠ (0, 0, 0, 0)))) := by
  sorry

end OMA.S_mo_346300
