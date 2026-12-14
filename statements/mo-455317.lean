import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Basic

namespace OMA.S_mo_455317

/-!
# (Non-)Rationality of Quotients of Symmetric Squares of Fermat Curves (MO 455317)

Let $K$ be a field of characteristic $0$ containing $I$ ($I^2 = -1$) and a primitive cube
root of unity $\omega$ ($\omega^2 + \omega + 1 = 0$). We analyze the quotient surfaces
$S_6 := F_6^{(2)} / \langle \omega_x, \omega_y \rangle$ for the Fermat sextic
$F_6 : x^6 + y^6 + 1 = 0$ and $S_4 := F_4^{(2)} / \langle i_x, i_y \rangle$ for the
Fermat quartic $F_4 : x^4 + y^4 + 1 = 0$.

1. Both quotient curves $F_6/\langle \omega_x,\omega_y\rangle$ and $F_4/\langle i_x,i_y\rangle$
   identify with the rational diagonal conic $u^2 + v^2 + 1 = 0$.
2. For $S_6$, the irregularity vanishes ($q = 0$), while $\bigwedge^2 H^0(F_6, \Omega^1)$
   carries a $6$-dimensional space of $H_6$-invariant holomorphic $2$-forms; moreover every
   non-identity element of $H_6$ fixes only isolated points on $F_6^{(2)}$ of types
   $\frac{1}{3}(1,1)$ and $\frac{1}{3}(1,2)$, across which every invariant holomorphic
   $2$-form extends to the minimal resolution, giving $p_g(\widetilde{S}_6) = 6 \ge 1$
   (hence $S_6$ is not rational).
3. For $S_4$, both $q = 0$ and $p_g = 0$, while $S_4 \to (F_4/H_4)^{(2)} \cong \mathbb{P}^2$
   is a $(\mathbb{Z}/2\mathbb{Z})^2$-cover branched along three reducible conics
   $B_0, B_1, B_2$ with no triple intersections; the $G_4$-invariant bicanonical factor
   $1 + x_1^2 x_2^2 + y_1^2 y_2^2$ vanishes to order $2$ on the diagonal and all three
   reflection curves, realizing the unique nowhere-vanishing bicanonical section
   $P_2(\widetilde{S}_4) = 1$ of an Enriques surface (hence $S_4$ is not rational).
-/

/-- The affine Fermat curve $x^n + y^n + 1 = 0$ over a commutative ring $K$. -/
def FermatCurve (n : ℕ) (K : Type*) [CommRing K] : Set (K × K) :=
  { p | p.1 ^ n + p.2 ^ n + 1 = 0 }

/-- The affine diagonal conic $u^2 + v^2 + 1 = 0$ over a commutative ring $K$. -/
def DiagConic (K : Type*) [CommRing K] : Set (K × K) :=
  { p | p.1 ^ 2 + p.2 ^ 2 + 1 = 0 }

/-- Rational parametrization of the diagonal conic $u^2 + v^2 + 1 = 0$ using $I^2 = -1$. -/
def conicParam {K : Type*} [Field K] (I t : K) : K × K :=
  (I * (t ^ 2 - 1) / (t ^ 2 + 1), I * (2 * t) / (t ^ 2 + 1))

/-- Monomial indices $(a,b)$ with $a + b \le n - 3$ indexing the basis
$\psi_{a,b} = x^a y^b\,dx / y^{n-1}$ of $H^0(F_n, \Omega^1)$. -/
def fermatOneFormIdx (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n - 2) ×ˢ Finset.range (n - 2)).filter fun ab => ab.1 + ab.2 ≤ n - 3

/-- Character weight in $(\mathbb{Z}/d\mathbb{Z})^2$ of $\psi_{a,b}$ under
$(x,y) \mapsto (\zeta x, y)$ and $(x,y) \mapsto (x, \zeta y)$. -/
def oneFormWeight (d : ℕ) (ab : ℕ × ℕ) : ZMod d × ZMod d :=
  ((ab.1 + 1 : ℕ), (ab.2 + 1 : ℕ))

/-- Canonical basis indices for $\bigwedge^2 H^0(F_n, \Omega^1) \cong H^0(F_n^{(2)}, K)$. -/
def sym2FormIdx (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (fermatOneFormIdx n ×ˢ fermatOneFormIdx n).filter fun p =>
    p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2 < p.2.2)

/-- $H_n$-invariant holomorphic $1$-form indices on $F_n$. -/
def invOneFormIdx (n d : ℕ) : Finset (ℕ × ℕ) :=
  (fermatOneFormIdx n).filter fun ab => oneFormWeight d ab = (0, 0)

/-- $H_n$-invariant holomorphic $2$-form indices on $F_n^{(2)}$. -/
def invSym2FormIdx (n d : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (sym2FormIdx n).filter fun p => oneFormWeight d p.1 + oneFormWeight d p.2 = (0, 0)

/-- The three homogeneous quadratic branch polynomials $B_0, B_1, B_2$ of
$S_4 \to (F_4/H_4)^{(2)} \cong \mathbb{P}^2$ in homogeneous coordinates $[\sigma_0:\sigma_1:\sigma_2]$. -/
def quarticBranch {K : Type*} [CommRing K] (j : Fin 3) (s0 s1 s2 : K) : K :=
  match j.val with
  | 0 => (s2 - s0) ^ 2 + s1 ^ 2
  | 1 => (s2 + s0) ^ 2 - s1 ^ 2
  | _ => s2 * s0

/-- The $G_4$-invariant polynomial factor $x_1^2 x_2^2 + y_1^2 y_2^2 + 1$ of the
Enriques bicanonical $2$-form $\Omega_2 = \tau_0^{\otimes 2} + \tau_x^{\otimes 2} + \tau_y^{\otimes 2}$
on $F_4 \times F_4$. -/
def enriquesFactor {K : Type*} [CommRing K] (p1 p2 : K × K) : K :=
  p1.1 ^ 2 * p2.1 ^ 2 + p1.2 ^ 2 * p2.2 ^ 2 + 1

theorem main :
    -- Part 1: Rationality of the quotient curves F_6/H_6 and F_4/H_4 via the diagonal conic
    (∀ (K : Type) [Field K] [CharZero K] (I ω : K),
      I ^ 2 = -1 → ω ^ 2 + ω + 1 = 0 →
      (∀ p ∈ FermatCurve 6 K,
        (p.1 ^ 3, p.2 ^ 3) ∈ DiagConic K ∧
        (ω * p.1, p.2) ∈ FermatCurve 6 K ∧
        (p.1, ω * p.2) ∈ FermatCurve 6 K ∧
        ((ω * p.1) ^ 3, p.2 ^ 3) = (p.1 ^ 3, p.2 ^ 3) ∧
        (p.1 ^ 3, (ω * p.2) ^ 3) = (p.1 ^ 3, p.2 ^ 3)) ∧
      (∀ p ∈ FermatCurve 4 K,
        (p.1 ^ 2, p.2 ^ 2) ∈ DiagConic K ∧
        (-p.1, p.2) ∈ FermatCurve 4 K ∧
        (p.1, -p.2) ∈ FermatCurve 4 K ∧
        ((-p.1) ^ 2, p.2 ^ 2) = (p.1 ^ 2, p.2 ^ 2) ∧
        (p.1 ^ 2, (-p.2) ^ 2) = (p.1 ^ 2, p.2 ^ 2)) ∧
      (∀ t : K, t ^ 2 + 1 ≠ 0 →
        conicParam I t ∈ DiagConic K ∧
        conicParam I t ≠ (I, 0) ∧
        (conicParam I t).2 / (I - (conicParam I t).1) = t) ∧
      (∀ p ∈ DiagConic K, p ≠ (I, 0) →
        (p.2 / (I - p.1)) ^ 2 + 1 ≠ 0 ∧
        conicParam I (p.2 / (I - p.1)) = p)) ∧
    -- Part 2: Fermat sextic S_6 = F_6^(2)/<ω_x, ω_y>: q = 0, p_g = 6 >= 1, isolated
    -- 1/3(1,1) and 1/3(1,2) quotient singularities with automatic holomorphic extension
    ((fermatOneFormIdx 6).card = 10 ∧
      (invOneFormIdx 6 3).card = 0 ∧
      (invSym2FormIdx 6 3).card = 6 ∧
      (∀ (K : Type) [Field K] [CharZero K] (ω : K), ω ^ 2 + ω + 1 = 0 →
        ∀ (a b : ZMod 3) (p q : K × K),
          let act : K × K → K × K := fun z => (ω ^ a.val * z.1, ω ^ b.val * z.2)
          act p = q → act q = p → p = q) ∧
      (∀ (K : Type) [Field K] (ω : K), ω ^ 3 = 1 →
        ∀ i j : ℕ, ((i + j + 2 : ℕ) : ZMod 3) = 0 →
          1 ≤ i + j ∧ 3 ∣ (i + j - 1) ∧
          ∀ x1 x2 : K, (ω * x1) ^ i * (ω * x2) ^ j * (ω * ω) = x1 ^ i * x2 ^ j) ∧
      (∀ (K : Type) [Field K] (ω : K), ω ^ 3 = 1 →
        ∀ i j : ℕ, ((i + 2 * j : ℕ) : ZMod 3) = 0 →
          ∀ s1 s2 : K, (ω * s1) ^ i * (ω ^ 2 * s2) ^ j * (ω * ω ^ 2) = s1 ^ i * s2 ^ j)) ∧
    -- Part 3: Fermat quartic S_4 = F_4^(2)/<i_x, i_y>: q = 0, p_g = 0, Enriques (Z/2)^2-cover
    -- of P^2 with zero triple branch intersections and explicit regular bicanonical section
    ((fermatOneFormIdx 4).card = 3 ∧
      (invOneFormIdx 4 2).card = 0 ∧
      (invSym2FormIdx 4 2).card = 0 ∧
      (∀ (K : Type) [Field K] [CharZero K] (s0 s1 s2 : K),
        quarticBranch 0 s0 s1 s2 = 0 →
        quarticBranch 1 s0 s1 s2 = 0 →
        quarticBranch 2 s0 s1 s2 = 0 →
        s0 = 0 ∧ s1 = 0 ∧ s2 = 0) ∧
      (∀ (K : Type) [Field K] [CharZero K] (I : K), I ^ 2 = -1 →
        ∀ (p1 p2 : K × K), p1 ∈ FermatCurve 4 K → p2 ∈ FermatCurve 4 K →
          enriquesFactor (-p1.1, p1.2) (-p2.1, p2.2) = enriquesFactor p1 p2 ∧
          enriquesFactor (p1.1, -p1.2) (p2.1, -p2.2) = enriquesFactor p1 p2 ∧
          enriquesFactor p2 p1 = enriquesFactor p1 p2 ∧
          2 * enriquesFactor p1 p2 = -((p1.1 ^ 2 - p2.1 ^ 2) ^ 2 + (p1.2 ^ 2 - p2.2 ^ 2) ^ 2) ∧
          enriquesFactor p1 p1 = 0 ∧
          enriquesFactor p1 (-p1.1, p1.2) = 0 ∧
          enriquesFactor p1 (p1.1, -p1.2) = 0 ∧
          enriquesFactor p1 (-p1.1, -p1.2) = 0 ∧
          (∀ t1 t2 : K, t1 ^ 2 + 1 ≠ 0 → t2 ^ 2 + 1 ≠ 0 →
            (p1.1 ^ 2, p1.2 ^ 2) = conicParam I t1 →
            (p2.1 ^ 2, p2.2 ^ 2) = conicParam I t2 →
            (p1.1 * p2.1) ^ 2 * quarticBranch 0 1 (t1 + t2) (t1 * t2) =
              -quarticBranch 1 1 (t1 + t2) (t1 * t2) ∧
            (p1.2 * p2.2) ^ 2 * quarticBranch 0 1 (t1 + t2) (t1 * t2) =
              -4 * quarticBranch 2 1 (t1 + t2) (t1 * t2) ∧
            enriquesFactor p1 p2 * quarticBranch 0 1 (t1 + t2) (t1 * t2) =
              2 * (t1 - t2) ^ 2))) := by
  sorry

end OMA.S_mo_455317
