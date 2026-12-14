import Mathlib.Data.Int.Basic

namespace OMA.S_mo_488075

/-!
# Formalization of MathOverflow 488075
Weighted / bigraded Koszul duality for polynomial algebras with generators in distinct positive
degrees (such as $H^\bullet_G(\mathrm{pt}, \overline{\mathbb{Q}}_\ell) \cong \overline{\mathbb{Q}}_\ell[x_1, \dots, x_r]$
with $\deg(x_i) = 2d_i$, where $d_1, \dots, d_r$ are the degrees of the Weyl group $W$):
1. Explicit integral weighted Koszul complex $K_\bullet(w) = \mathbb{Z}[x_1, \dots, x_r] \otimes \Lambda^\bullet(\mathbb{Z}^r)$
   with differential $d$ ($d^2 = 0$), preserving both the internal weighted degree and the Koszul degree,
   and an explicit integral contracting homotopy $h$ ($dh + hd = \mathrm{id}$ away from $(0, \emptyset)$),
   proving exactness of the weighted Koszul resolution of $\mathbb{Z}$.
2. Exact bigraded Ext / exterior dual algebra $\operatorname{Ext}_A^{p, q}(\mathbb{Z}, \mathbb{Z}) \cong \Lambda^p(\mathbb{Z}^r)_q$
   with total dimension $2^r$, strict diagonal concentration when all weights are $1$ (classical Koszul
   grading), and failure of degree-1 Koszulness whenever all weights are $\ge 2$ (as in $w_i = 2d_i$).
3. Exact weighted Koszul Hilbert–Poincaré duality identity $H_A(t) \cdot P_E(-1, t) = 1$ for every
   positive weight vector $w = (w_1, \dots, w_r)$.
4. Concrete Weyl-group witness for $G = \mathrm{GL}_2$ ($W = S_2$, degrees $d = (1, 2)$, weights $w = (2, 4)$).
-/

/-! ### 1. Length-Indexed Vectors, Weights, and Gradings -/

/-- Length-indexed vectors for monomials, exterior basis subsets, and generator weights. -/
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)
deriving DecidableEq

/-- All-zero exponent vector. -/
def zeroVec : (r : Nat) → Vec Nat r
  | 0 => .nil
  | n + 1 => .cons 0 (zeroVec n)

/-- All-false exterior subset vector (empty subset $\emptyset$). -/
def falseVec : (r : Nat) → Vec Bool r
  | 0 => .nil
  | n + 1 => .cons false (falseVec n)

/-- All-ones weight vector (classical Koszul degree-1 grading). -/
def onesVec : (r : Nat) → Vec Nat r
  | 0 => .nil
  | n + 1 => .cons 1 (onesVec n)

/-- Predicate stating that all generator weights are strictly positive. -/
def AllPos : {r : Nat} → Vec Nat r → Prop
  | 0, .nil => True
  | _ + 1, .cons a ws => 0 < a ∧ AllPos ws

/-- Predicate stating that all generator weights are at least $2$ (e.g. even Weyl degrees $2d_i$). -/
def AllGeTwo : {r : Nat} → Vec Nat r → Prop
  | 0, .nil => True
  | _ + 1, .cons a ws => 2 ≤ a ∧ AllGeTwo ws

/-- Sum of entries of a `Nat` vector (polynomial Koszul degree of a monomial). -/
def sumVec : {r : Nat} → Vec Nat r → Nat
  | 0, .nil => 0
  | _ + 1, .cons a m => a + sumVec m

/-- Number of `true` entries in a `Bool` vector (exterior / homological degree $p$). -/
def popcount : {r : Nat} → Vec Bool r → Nat
  | 0, .nil => 0
  | _ + 1, .cons b S => (if b then 1 else 0) + popcount S

/-- Weighted degree of a monomial $x_1^{m_1} \cdots x_r^{m_r}$ with weights $w$. -/
def dotNat : {r : Nat} → Vec Nat r → Vec Nat r → Nat
  | 0, .nil, .nil => 0
  | _ + 1, .cons w ws, .cons a m => w * a + dotNat ws m

/-- Weighted internal degree of an exterior basis element $e_S$ with weights $w$. -/
def dotBool : {r : Nat} → Vec Nat r → Vec Bool r → Nat
  | 0, .nil, .nil => 0
  | _ + 1, .cons w ws, .cons b S => (if b then w else 0) + dotBool ws S

/-- Total internal weighted degree of a Koszul basis element $(m, S)$. -/
def wtDeg {r : Nat} (w : Vec Nat r) (m : Vec Nat r) (S : Vec Bool r) : Nat :=
  dotNat w m + dotBool w S

/-- Decidable test for the zero monomial vector. -/
def isZeroVec : {r : Nat} → Vec Nat r → Bool
  | 0, .nil => true
  | _ + 1, .cons a m => (a == 0) && isZeroVec m

/-- Decidable test for the empty exterior subset. -/
def isFalseVec : {r : Nat} → Vec Bool r → Bool
  | 0, .nil => true
  | _ + 1, .cons b S => (!b) && isFalseVec S

/-! ### 2. Integral Weighted Koszul Complex $K_\bullet(w)$ and Contracting Homotopy -/

/-- A chain in the weighted Koszul complex $K_\bullet(w)$, represented by its integer
coefficients on basis elements `(m, S)`. -/
abbrev KoszulChain (r : Nat) := Vec Nat r → Vec Bool r → Int

/-- Koszul differential $d : K_{p+1}(w) \to K_p(w)$ over $\mathbb{Z}$. -/
def koszulD : (r : Nat) → KoszulChain r → KoszulChain r
  | 0, _, .nil, .nil => 0
  | n + 1, f, .cons a m, .cons false S =>
      (match a with
       | 0 => 0
       | a' + 1 => f (.cons a' m) (.cons true S)) +
      koszulD n (fun m' S' => f (.cons a m') (.cons false S')) m S
  | n + 1, f, .cons a m, .cons true S =>
      -koszulD n (fun m' S' => f (.cons a m') (.cons true S')) m S

/-- Integral contracting homotopy $h : K_p(w) \to K_{p+1}(w)$ over $\mathbb{Z}$
(first-active-index homotopy). -/
def koszulH : (r : Nat) → KoszulChain r → KoszulChain r
  | 0, _, .nil, .nil => 0
  | _ + 1, f, .cons a m, .cons true S =>
      f (.cons (a + 1) m) (.cons false S)
  | n + 1, f, .cons 0 m, .cons false S =>
      koszulH n (fun m' S' => f (.cons 0 m') (.cons false S')) m S
  | _ + 1, _, .cons (_ + 1) _, .cons false _ => 0

/-- Support predicate: `f` is homogeneous of internal weighted degree `q` and homological degree `p`. -/
def IsHomog {r : Nat} (w : Vec Nat r) (p q : Nat) (f : KoszulChain r) : Prop :=
  ∀ m S, (popcount S ≠ p ∨ wtDeg w m S ≠ q) → f m S = 0

/-! ### 3. Weighted Hilbert Series & Bigraded Exterior Dual (Ext) Ranks -/

/-- Sum of `g k` for `k = 0, 1, ..., n` (inclusive). -/
def sumNat (n : Nat) (g : Nat → Nat) : Nat :=
  match n with
  | 0 => g 0
  | m + 1 => sumNat m g + g (m + 1)

/-- Integer sum of `g k` for `k = 0, 1, ..., n` (inclusive). -/
def sumInt (n : Nat) (g : Nat → Int) : Int :=
  match n with
  | 0 => g 0
  | m + 1 => sumInt m g + g (m + 1)

/-- Dimension `polyRank w n` of the degree-`n` component $A_n$ of the weighted polynomial
algebra $A = k[x_1, \dots, x_r]$ with generator weights $w$ (assuming `AllPos w`). -/
def polyRank : {r : Nat} → Vec Nat r → Nat → Nat
  | 0, .nil, n => if n = 0 then 1 else 0
  | _ + 1, .cons w ws, n =>
      if w = 0 then 0
      else sumNat (n / w) (fun k => polyRank ws (n - k * w))

/-- Bigraded rank `extRank w p q` of $\operatorname{Ext}_A^{p, q}(k, k) \cong \Lambda^p(V^\vee)_q$:
number of subsets $S \subseteq \{1, \dots, r\}$ of size $p$ and weight sum $q$. -/
def extRank : {r : Nat} → Vec Nat r → Nat → Nat → Nat
  | 0, .nil, p, q => if p = 0 ∧ q = 0 then 1 else 0
  | _ + 1, .cons w ws, p, q =>
      extRank ws p q +
      (if 1 ≤ p ∧ w ≤ q then extRank ws (p - 1) (q - w) else 0)

/-- Signed Euler coefficient `extEuler w n` of $t^n$ in $P_E(-1, t) = \prod_{i=1}^r (1 - t^{w_i})$. -/
def extEuler : {r : Nat} → Vec Nat r → Nat → Int
  | 0, .nil, n => if n = 0 then 1 else 0
  | _ + 1, .cons w ws, n =>
      extEuler ws n - (if w ≤ n then extEuler ws (n - w) else 0)

/-- Explicit Weyl-group weight vector for $G = \mathrm{GL}_2$ ($W = S_2$, degrees $d = (1, 2)$,
cohomological weights $w = (2, 4)$). -/
def gl2Weights : Vec Nat 2 := .cons 2 (.cons 4 .nil)

/-! ### 4. Main Theorem Statement -/

theorem main :
    -- Part 1: Integral weighted Koszul resolution (d² = 0, contracting homotopy, exactness, bigrading)
    ((∀ (r : Nat) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r),
        koszulD r (koszulD r f) m S = 0) ∧
     (∀ (r : Nat) (f : KoszulChain r) (m : Vec Nat r) (S : Vec Bool r),
        koszulD r (koszulH r f) m S + koszulH r (koszulD r f) m S =
          if isZeroVec m && isFalseVec S then 0 else f m S) ∧
     (∀ (r : Nat) (f : KoszulChain r),
        (∀ m S, koszulD r f m S = 0) → f (zeroVec r) (falseVec r) = 0 →
        ∃ g : KoszulChain r, ∀ m S, koszulD r g m S = f m S) ∧
     (∀ (r : Nat) (w : Vec Nat r) (p q : Nat) (f : KoszulChain r),
        IsHomog w (p + 1) q f → IsHomog w p q (koszulD r f)) ∧
     (∀ (r : Nat) (w : Vec Nat r) (p q : Nat) (f : KoszulChain r),
        IsHomog w p q f → IsHomog w (p + 1) q (koszulH r f))) ∧
    -- Part 2: Bigraded Ext / exterior dual structure (classical Koszul diagonal vs. Weyl weights ≥ 2)
    ((∀ (r : Nat) (w : Vec Nat r) (n : Nat),
        extEuler w n = sumInt r (fun p => (if p % 2 = 0 then (1 : Int) else -1) * (extRank w p n : Int))) ∧
     (∀ (r : Nat) (p q : Nat), p ≠ q → extRank (onesVec r) p q = 0) ∧
     (∀ (r : Nat) (w : Vec Nat r), AllGeTwo w → polyRank w 1 = 0 ∧ extRank w 1 1 = 0) ∧
     (∀ (r : Nat) (w : Vec Nat r),
        sumNat r (fun p => sumNat (sumVec w)
          (fun q => extRank w p q)) = 2 ^ r)) ∧
    -- Part 3: Exact weighted Koszul Hilbert–Poincaré duality H_A(t) · P_E(-1, t) = 1
    (∀ (r : Nat) (w : Vec Nat r), AllPos w →
      ∀ n : Nat, sumInt n (fun k => (polyRank w k : Int) * extEuler w (n - k)) =
        if n = 0 then 1 else 0) ∧
    -- Part 4: Concrete G = GL₂ (W = S₂, weights 2, 4) equivariant cohomology & exterior dual witness
    (AllPos gl2Weights ∧ AllGeTwo gl2Weights ∧
     polyRank gl2Weights 1 = 0 ∧
     polyRank gl2Weights 0 = 1 ∧ polyRank gl2Weights 2 = 1 ∧
     polyRank gl2Weights 4 = 2 ∧ polyRank gl2Weights 6 = 2 ∧
     extRank gl2Weights 1 2 = 1 ∧ extRank gl2Weights 1 4 = 1 ∧ extRank gl2Weights 2 6 = 1 ∧
     extEuler gl2Weights 0 = 1 ∧ extEuler gl2Weights 2 = -1 ∧
     extEuler gl2Weights 4 = -1 ∧ extEuler gl2Weights 6 = 1) := by
  sorry

end OMA.S_mo_488075
