import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic

/-!
# Do residues commute with transverse base change? (MO-300419)

For a pullback square of smooth $\mathbb{Z}[1/n]$-schemes
$$
\begin{array}{ccc}
Z & \xrightarrow{g} & W \\
\downarrow & & \downarrow \\
X & \xrightarrow{f} & Y
\end{array}
$$
where $Z \hookrightarrow X$ and $W \hookrightarrow Y$ are smooth codimension-$1$ closed
embeddings, the question asks whether the Gysin/residue map commutes with base change
($\operatorname{res}_Z f^* \alpha = g^* \operatorname{res}_W \alpha$) whenever the
square is **transverse**, defined by exactness of the cotangent sequence on $Z$:
$$
0 \longrightarrow \Omega_Y|_Z \xrightarrow{\;\alpha\;} \Omega_X|_Z \oplus \Omega_W|_Z
  \xrightarrow{\;\beta\;} \Omega_Z \longrightarrow 0.
$$

The answer is **yes**: transversality is equivalent to the conormal pullback
$g^* \mathcal{N}^*_{W/Y} \to \mathcal{N}^*_{Z/X}$ being an isomorphism (ramification
index $e = 1$), and under a general pullback $f^*(t) = u(s) s^e$ ($u(0) \neq 0$) the
residue scales by $e$, hence commutes precisely when $e = 1$ (and fails in general
when $e \ge 2$ with $n \nmid (e - 1)$).

We formalize all four components:
1. **Exact cotangent sequence & transversality criterion**: on a fiber $z \in Z$ with
   $\Omega_Y|_z = K \cdot dt \oplus V_W$, $\Omega_X|_z = K \cdot ds \oplus V_Z$, and
   conormal Jacobian coefficient $c \in K$, the sequence $0 \to (K \times V_W) \to
   (K \times V_Z) \times V_W \to V_Z \to 0$ is always a complex with $\beta$ surjective,
   and is short exact **if and only if** $c \neq 0$.
2. **Conormal derivative characterization of ramification index $e$**: for $f^*(t) =
   u(s) s^e \in K[s]$ with $u(0) \neq 0$ and $e \ge 1$, the conormal derivative at $s = 0$
   is nonzero **if and only if** $e = 1$ (equaling $u(0)$ for $e = 1$ and $0$ for $e \ge 2$).
3. **Exact logarithmic-derivative residue scaling**: for any $u \in K[s]$ and $e \ge 1$,
   $s (u s^e)' = (e u + s u') s^e$, so the algebraic logarithmic residue of $d(f^* t)/(f^* t)$
   at $s = 0$ equals $(e : K)$ (hence $1$ for transverse $e = 1$, and $e$ in general).
4. **Mod-$n$ Kummer/tame residue commutation and non-transverse obstruction**: in
   $\mathbb{Z}/n\mathbb{Z}$, pullback scales the tame residue by $(e : \mathrm{ZMod}\,n)$,
   so it commutes unconditionally for transverse base change ($e = 1$), whereas for
   non-transverse base change ($e \ge 2$) the generator $m = 1$ commutes if and only if
   $n \mid (e - 1)$ (failing for $e = 2$ whenever $n \ge 2$).
-/

namespace OMA.S_mo_300419

/-- First map $\alpha : \Omega_Y|_z \to \Omega_X|_z \oplus \Omega_W|_z$ in the cotangent
sequence of a pullback square at $z \in Z$, with conormal Jacobian coefficient $c \in K$
and tangential pullback $g^* : V_W \to V_Z$. -/
def cotangentAlpha {K V_W V_Z : Type*} [CommRing K] [AddCommGroup V_W] [AddCommGroup V_Z]
    (gStar : V_W →+ V_Z) (c : K) (x : K × V_W) : (K × V_Z) × V_W :=
  ((c * x.1, gStar x.2), -x.2)

/-- Second map $\beta : \Omega_X|_z \oplus \Omega_W|_z \to \Omega_Z|_z$ in the cotangent
sequence of a pullback square at $z \in Z$. -/
def cotangentBeta (K : Type*) {V_W V_Z : Type*} [AddCommGroup V_W] [AddCommGroup V_Z]
    (gStar : V_W →+ V_Z) (y : (K × V_Z) × V_W) : V_Z :=
  y.1.2 + gStar y.2

/-- Short exactness of $0 \to (K \times V_W) \xrightarrow{\alpha} (K \times V_Z) \times V_W
\xrightarrow{\beta} V_Z \to 0$. -/
def IsShortExactCotangent {K V_W V_Z : Type*} [CommRing K] [AddCommGroup V_W] [AddCommGroup V_Z]
    (gStar : V_W →+ V_Z) (c : K) : Prop :=
  Function.Injective (cotangentAlpha gStar c) ∧
  Function.Surjective (cotangentBeta K gStar) ∧
  ∀ y, cotangentBeta K gStar y = 0 ↔ ∃ x, cotangentAlpha gStar c x = y

/-- Conormal derivative $\left.\frac{d}{ds}(u(s) s^e)\right|_{s=0}$ of the pullback $f^*(t) = u(s) s^e$. -/
noncomputable def conormalDerivCoeff {K : Type*} [CommRing K] (u : Polynomial K) (e : ℕ) : K :=
  (Polynomial.derivative (u * Polynomial.X ^ e)).eval 0

/-- Numerator $e \cdot u(s) + s \cdot u'(s)$ in the logarithmic derivative
$s \cdot (u(s) s^e)' = (e \cdot u(s) + s \cdot u'(s)) \cdot s^e$. -/
noncomputable def logDerivNumer {K : Type*} [CommRing K] (u : Polynomial K) (e : ℕ) : Polynomial K :=
  Polynomial.C (e : K) * u + Polynomial.X * Polynomial.derivative u

/-- Algebraic logarithmic residue at $s = 0$ of $\frac{d(u(s) s^e)}{u(s) s^e}$. -/
noncomputable def logResidueAtZero {K : Type*} [Field K] (u : Polynomial K) (e : ℕ) : K :=
  (logDerivNumer u e).eval 0 / u.eval 0

/-- Mod-$n$ tame/Kummer residue of a function of valuation $m \in \mathbb{Z}$ along a divisor. -/
def tameResidueMod (n : ℕ) (m : ℤ) : ZMod n :=
  (m : ZMod n)

theorem main :
    -- 1. Cotangent sequence is always a complex with beta surjective, and short exact <-> c != 0
    (∀ (K V_W V_Z : Type*) [Field K] [AddCommGroup V_W] [AddCommGroup V_Z]
      (gStar : V_W →+ V_Z) (c : K),
      (∀ x, cotangentBeta K gStar (cotangentAlpha gStar c x) = 0) ∧
      Function.Surjective (cotangentBeta K gStar) ∧
      (IsShortExactCotangent gStar c ↔ c ≠ 0)) ∧
    -- 2. Conormal derivative of u(s)*s^e at s=0 is nonzero iff e = 1 (transversality)
    (∀ (K : Type*) [Field K] (u : Polynomial K), u.eval 0 ≠ 0 →
      conormalDerivCoeff u 1 = u.eval 0 ∧
      (∀ e : ℕ, 2 ≤ e → conormalDerivCoeff u e = 0) ∧
      (∀ e : ℕ, 1 ≤ e → (conormalDerivCoeff u e ≠ 0 ↔ e = 1))) ∧
    -- 3. Exact logarithmic-derivative polynomial identity and residue scaling by e
    (∀ (K : Type*) [Field K] (u : Polynomial K) (e : ℕ), 1 ≤ e →
      Polynomial.X * Polynomial.derivative (u * Polynomial.X ^ e) =
        logDerivNumer u e * Polynomial.X ^ e ∧
      (u.eval 0 ≠ 0 → logResidueAtZero u e = (e : K))) ∧
    -- 4. Mod-n tame residue commutation for e = 1 and exact obstruction for e >= 2
    (∀ (n : ℕ) (e : ℕ) (m : ℤ),
      tameResidueMod n ((e : ℤ) * m) = (e : ZMod n) * tameResidueMod n m) ∧
    (∀ (n : ℕ) (m : ℤ), tameResidueMod n ((1 : ℤ) * m) = tameResidueMod n m) ∧
    (∀ (n e : ℕ), 1 ≤ e →
      (tameResidueMod n (e : ℤ) = tameResidueMod n 1 ↔ (n : ℤ) ∣ ((e : ℤ) - 1))) ∧
    (∀ (n : ℕ), 2 ≤ n → tameResidueMod n 2 ≠ tameResidueMod n 1) := by
  sorry

end OMA.S_mo_300419
