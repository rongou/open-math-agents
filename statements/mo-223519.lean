import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-!
# Homological Pontryagin character on $KO$-homology via the $\hat{A}$-genus and the $K3^n$ generator

Faithful formalization of MathOverflow question 223519:
"Which map realizes the isomorphism $KO_n(X) \otimes \mathbb{Q} \to \bigoplus_{i \in \mathbb{Z}} H_{n-4i}(X; \mathbb{Q})$?"

In Jakob's bordism-type description of $KO$-homology by Spin triples $[M, x, f]$, the rational
homological Pontryagin character is given by
$$[M, x, f] \longmapsto f_*\!\bigl(\mathrm{ph}(x) \cup \hat{A}(TM) \cap [M]\bigr),$$
using the $\hat{A}$-genus (characteristic power series $\frac{x/2}{\sinh(x/2)} = 1 - \frac{1}{24} x^2 + \frac{7}{5760} x^4 - \cdots$)
rather than the Hirzebruch $L$-genus ($\frac{x}{\tanh(x)} = 1 + \frac{1}{3} x^2 - \frac{1}{45} x^4 + \cdots$).
Moreover, $\mathbb{C}P^2$ is not Spin ($w_2(\mathbb{C}P^2) = c_1(\mathbb{C}P^2) \bmod 2 = 3 \bmod 2 \neq 0$,
and $\hat{A}_1(\mathbb{C}P^2) = -1/8 \notin \mathbb{Z}$), whereas the $K3$ surface is a closed Spin 4-manifold
with $p_1(K3) = -48$ and $\hat{A}_1(K3) = -p_1(K3)/24 = 2 \neq 0$, so by multiplicativity of the $\hat{A}$-genus
the scaled Spin triple $\frac{1}{2^n}[K3^n, 1, \mathrm{pt}]$ maps to $1 \in H_0(\mathrm{pt}; \mathbb{Q})$ and
generates $KO_{4n}(\mathrm{pt}) \otimes \mathbb{Q} \cong \mathbb{Q}$ for every $n \in \mathbb{N}$.

Credit: @yhay81
-/

namespace OMA.S_mo_223519

/-- Degree-4 $\hat{A}$-genus polynomial $\hat{A}_1(p_1) = -p_1 / 24$. -/
def aHat1 (p1 : ℚ) : ℚ := -p1 / 24

/-- Degree-8 $\hat{A}$-genus polynomial $\hat{A}_2(p_1, p_2) = (7 p_1^2 - 4 p_2) / 5760$. -/
def aHat2 (p1 p2 : ℚ) : ℚ := (7 * p1 ^ 2 - 4 * p2) / 5760

/-- Degree-4 Hirzebruch $L$-genus polynomial $L_1(p_1) = p_1 / 3$. -/
def hirzebruchL1 (p1 : ℚ) : ℚ := p1 / 3

/-- Degree-8 Hirzebruch $L$-genus polynomial $L_2(p_1, p_2) = (7 p_2 - p_1^2) / 45$. -/
def hirzebruchL2 (p1 p2 : ℚ) : ℚ := (7 * p2 - p1 ^ 2) / 45

/-- $(H_0, H_4)$ components of the $KO$-homological Pontryagin character
$\mathrm{ph}(x) \cup \hat{A}(TM) \cap [M]$ on a 4-manifold with $\mathrm{ph}(x) = (\mathrm{ph}_0, \mathrm{ph}_4)$
and first Pontryagin number $p_1$. -/
def phStarAHat (ph0 ph4 p1 : ℚ) : ℚ × ℚ :=
  (ph4 + ph0 * aHat1 p1, ph0)

/-- Candidate map using the Hirzebruch $L$-genus instead of $\hat{A}(TM)$. -/
def phStarL (ph0 ph4 p1 : ℚ) : ℚ × ℚ :=
  (ph4 + ph0 * hirzebruchL1 p1, ph0)

/-- The $\hat{A}$-genus and $L$-genus multiplicative sequences, their discrepancy in degree 4,
the non-Spin obstruction of $\mathbb{C}P^2$, and the $K3^n$ generator of $KO_{4n}(\mathrm{pt}) \otimes \mathbb{Q}$. -/
theorem main :
    (∀ x1 x2 : ℚ,
      let p1 := x1 ^ 2 + x2 ^ 2
      let p2 := x1 ^ 2 * x2 ^ 2
      ((-1 / 24 : ℚ) * x1 ^ 2 + (-1 / 24 : ℚ) * x2 ^ 2 = aHat1 p1) ∧
      ((7 / 5760 : ℚ) * x1 ^ 4 + (-1 / 24 : ℚ) * (-1 / 24 : ℚ) * x1 ^ 2 * x2 ^ 2 +
        (7 / 5760 : ℚ) * x2 ^ 4 = aHat2 p1 p2) ∧
      ((1 / 3 : ℚ) * x1 ^ 2 + (1 / 3 : ℚ) * x2 ^ 2 = hirzebruchL1 p1) ∧
      ((-1 / 45 : ℚ) * x1 ^ 4 + (1 / 3 : ℚ) * (1 / 3 : ℚ) * x1 ^ 2 * x2 ^ 2 +
        (-1 / 45 : ℚ) * x2 ^ 4 = hirzebruchL2 p1 p2)) ∧
    (((1 / 6 : ℚ) * (1 / 4 : ℚ) + (-1 / 24 : ℚ) = 0) ∧
      ((1 / 120 : ℚ) * (1 / 16 : ℚ) + (1 / 6 : ℚ) * (1 / 4 : ℚ) * (-1 / 24 : ℚ) +
        (7 / 5760 : ℚ) = 0) ∧
      ((1 / 6 : ℚ) + (1 / 3 : ℚ) = (1 / 2 : ℚ)) ∧
      ((1 / 120 : ℚ) + (1 / 6 : ℚ) * (1 / 3 : ℚ) + (-1 / 45 : ℚ) = (1 / 24 : ℚ))) ∧
    (∀ p1 : ℚ, aHat1 p1 = -(1 / 8 : ℚ) * hirzebruchL1 p1) ∧
    (∀ ph0 ph4 p1 : ℚ, ph0 ≠ 0 → p1 ≠ 0 →
      phStarAHat ph0 ph4 p1 ≠ phStarL ph0 ph4 p1) ∧
    ((3 : ℕ) % 2 ≠ 0 ∧ hirzebruchL1 3 = 1 ∧ aHat1 3 = -(1 / 8 : ℚ)) ∧
    (aHat1 (-48) = 2 ∧ phStarAHat 1 0 (-48) = (2, 1) ∧
      ∀ n : ℕ, ((1 / 2 : ℚ) ^ n) * (aHat1 (-48)) ^ n = 1 ∧ (aHat1 (-48)) ^ n ≠ 0) := by
  sorry

end OMA.S_mo_223519
