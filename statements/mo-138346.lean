import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_138346

/-!
Formalization of MathOverflow 138346:
"Usefulness of polynomial ideals for graphs"

We formalize from first principles on concrete multivariate polynomials
`ℚ[x₀, ..., x_{n-1}]` (`MPoly n`) and finite graphs `G = (Fin n, E)`:
1. **Alon's Combinatorial Nullstellensatz — Theorem 1.1 (Ideal Membership)**:
   For finite sets `S₀, ..., S_{n-1} ⊂ ℚ` of distinct elements (`List.Nodup`),
   a polynomial `f ∈ ℚ[x₀, ..., x_{n-1}]` vanishes on `∏ᵢ Sᵢ` if and only if
   `f` lies in the ideal `⟨g_{S₀}(x₀), ..., g_{S_{n-1}}(x_{n-1})⟩`, where
   `g_{Sᵢ}(xᵢ) = ∏_{s ∈ Sᵢ} (xᵢ - s)`.
2. **Alon's Combinatorial Nullstellensatz — Theorem 1.2 (Non-vanishing)**:
   If `deg(f) ≤ ∑ᵢ tᵢ`, the coefficient of `∏ᵢ xᵢ^{tᵢ}` in `f` is nonzero, and
   `|Sᵢ| > tᵢ` with `Nodup (Sᵢ)`, then `∃ a ∈ ∏ᵢ Sᵢ` with `f(a) ≠ 0`.
3. **Graph Polynomial & Ideal Characterization of Colorability**:
   For any graph `G` on `Fin n` with graph polynomial
   `f_G = ∏_{(i,j) ∈ E} (xᵢ - xⱼ)`:
   - `f_G(c) ≠ 0 ↔ c` is a proper coloring of `G`;
   - `G` has no proper `S`-coloring iff `f_G ∈ I_S = ⟨g_S(x₀), ..., g_S(x_{n-1})⟩`;
   - **Alon-Tarsi List-Coloring Theorem**: if `∑ᵢ tᵢ = |E(G)|` and the
     coefficient of `∏ᵢ xᵢ^{tᵢ}` in `f_G` is nonzero, then `G` admits a proper
     list-coloring for every list assignment `Lᵢ` with `|Lᵢ| > tᵢ` and `Nodup (Lᵢ)`.
4. **Concrete `K₃` Witness**:
   `f_{K₃} ∈ I_{[0, 1]}` (non-2-colorability via ideal membership), while
   `coeff(f_{K₃}, (2, 1, 0)) ≠ 0`, yielding universal `(3, 2, 1)`-list-colorability
   and `f_{K₃} ∉ I_{[0, 1, 2]}`.
-/

/-- Concrete multivariate polynomials `ℚ[x₀, ..., x_{n-1}]` by recursion on `n`:
`MPoly 0 = ℚ` and `MPoly (n + 1) = List (MPoly n)` (coefficients in powers of `x₀`). -/
abbrev MPoly : Nat → Type
  | 0 => Rat
  | n + 1 => List (MPoly n)

/-- Zero polynomial in `ℚ[x₀, ..., x_{n-1}]`. -/
def zeroP : (n : Nat) → MPoly n
  | 0 => (0 : Rat)
  | _ + 1 => []

/-- Constant polynomial `1` in `ℚ[x₀, ..., x_{n-1}]`. -/
def oneP : (n : Nat) → MPoly n
  | 0 => (1 : Rat)
  | n + 1 => [oneP n]

/-- Lift a rational constant into `ℚ[x₀, ..., x_{n-1}]`. -/
def constP : (n : Nat) → Rat → MPoly n
  | 0, r => r
  | n + 1, r => [constP n r]

/-- Coordinate variable `x_i` in `ℚ[x₀, ..., x_{n-1}]`. -/
def varP : {n : Nat} → Fin n → MPoly n
  | n + 1, ⟨0, _⟩ => [zeroP n, oneP n]
  | n + 1, ⟨k + 1, hk⟩ => [varP (n := n) ⟨k, Nat.lt_of_succ_lt_succ hk⟩]

/-- Componentwise addition of coefficient lists. -/
def addList {α : Type} (addA : α → α → α) : List α → List α → List α
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => addA p q :: addList addA ps qs

/-- Addition of multivariate polynomials. -/
def addP : {n : Nat} → MPoly n → MPoly n → MPoly n
  | 0, a, b => (a : Rat) + (b : Rat)
  | _ + 1, ps, qs => addList addP ps qs

/-- Negation of a multivariate polynomial. -/
def negP : {n : Nat} → MPoly n → MPoly n
  | 0, a => -(a : Rat)
  | _ + 1, ps => ps.map negP

/-- Subtraction of multivariate polynomials. -/
def subP {n : Nat} (p q : MPoly n) : MPoly n :=
  addP p (negP q)

/-- Cauchy convolution of coefficient lists. -/
def mulList {α : Type} (z : α) (addA mulA : α → α → α) : List α → List α → List α
  | [], _ => []
  | p :: ps, qs => addList addA (qs.map (mulA p)) (z :: mulList z addA mulA ps qs)

/-- Multiplication of multivariate polynomials. -/
def mulP : {n : Nat} → MPoly n → MPoly n → MPoly n
  | 0, a, b => (a : Rat) * (b : Rat)
  | n + 1, ps, qs => mulList (zeroP n) addP mulP ps qs

/-- Evaluation of a coefficient list in `x₀`. -/
def evalList {n : Nat} (evalN : MPoly n → (Fin n → Rat) → Rat) :
    List (MPoly n) → Rat → (Fin n → Rat) → Rat
  | [], _, _ => 0
  | p :: ps, x0, a' => evalN p a' + x0 * evalList evalN ps x0 a'

/-- Evaluation of a multivariate polynomial at `a : Fin n → ℚ`. -/
def eval : {n : Nat} → MPoly n → (Fin n → Rat) → Rat
  | 0, c, _ => c
  | _ + 1, ps, a => evalList eval ps (a 0) (fun i => a i.succ)

/-- Coefficient of the monomial `∏ᵢ xᵢ^{dᵢ}` in `p`. -/
def coeff : {n : Nat} → MPoly n → (Fin n → Nat) → Rat
  | 0, c, _ => c
  | _ + 1, ps, d =>
    match (ps : List (MPoly _))[d 0]? with
    | none => 0
    | some p => coeff p (fun i => d i.succ)

/-- Sum of exponents `∑ᵢ dᵢ`. -/
def sumExp : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, d => d 0 + sumExp (fun i => d i.succ)

/-- `p` has total degree at most `D`. -/
def HasTotalDeg {n : Nat} (D : Nat) (p : MPoly n) : Prop :=
  ∀ d : Fin n → Nat, D < sumExp d → coeff p d = 0

/-- Polynomial `g_S(x_i) = ∏_{s ∈ S} (x_i - s)` in `ℚ[x₀, ..., x_{n-1}]`. -/
def vanishingPoly {n : Nat} (i : Fin n) : List Rat → MPoly n
  | [] => oneP n
  | s :: ss => mulP (subP (varP i) (constP n s)) (vanishingPoly i ss)

/-- Coefficientwise equality of polynomials (modulo trailing zeros). -/
def polyEq {n : Nat} (p q : MPoly n) : Prop :=
  ∀ d : Fin n → Nat, coeff p d = coeff q d

/-- Partial sum `∑_{j < k} h_j * g_{S_j}(x_j)`. -/
def idealSum {n : Nat} (S : Fin n → List Rat) (h : Fin n → MPoly n) :
    (k : Nat) → k ≤ n → MPoly n
  | 0, _ => zeroP n
  | k + 1, hk =>
    addP (idealSum S h k (Nat.le_of_succ_le hk))
      (mulP (h ⟨k, hk⟩) (vanishingPoly ⟨k, hk⟩ (S ⟨k, hk⟩)))

/-- Membership in the ideal `⟨g_{S₀}(x₀), ..., g_{S_{n-1}}(x_{n-1})⟩`. -/
def InGridIdeal {n : Nat} (S : Fin n → List Rat) (f : MPoly n) : Prop :=
  ∃ h : Fin n → MPoly n, polyEq f (idealSum S h n (Nat.le_refl n))

/-- A finite graph on `Fin n` given by a list of edges `(u, v)`. -/
structure FinGraph (n : Nat) where
  edges : List (Fin n × Fin n)

/-- Graph polynomial `f_G = ∏_{(u, v) ∈ E} (x_u - x_v)`. -/
def graphPolyList {n : Nat} : List (Fin n × Fin n) → MPoly n
  | [] => oneP n
  | e :: es => mulP (subP (varP e.1) (varP e.2)) (graphPolyList es)

def graphPoly {n : Nat} (G : FinGraph n) : MPoly n :=
  graphPolyList G.edges

/-- Proper coloring of `G` with colors in `ℚ`. -/
def IsProperColoring {n : Nat} (G : FinGraph n) (c : Fin n → Rat) : Prop :=
  ∀ e ∈ G.edges, c e.1 ≠ c e.2

/-- The complete graph `K₃` on `Fin 3`. -/
def graphK3 : FinGraph 3 :=
  ⟨[(0, 1), (0, 2), (1, 2)]⟩

theorem main :
    -- (1) Alon's Combinatorial Nullstellensatz (Theorem 1.1: Ideal Membership)
    (∀ (n : Nat) (S : Fin n → List Rat) (f : MPoly n),
      (∀ i, (S i).Nodup) →
      ((∀ a : Fin n → Rat, (∀ i, a i ∈ S i) → eval f a = 0) ↔ InGridIdeal S f)) ∧
    -- (2) Alon's Combinatorial Nullstellensatz (Theorem 1.2: Non-vanishing from Leading Monomial)
    (∀ (n : Nat) (S : Fin n → List Rat) (t : Fin n → Nat) (f : MPoly n),
      (∀ i, (S i).Nodup) →
      (∀ i, t i < (S i).length) →
      HasTotalDeg (sumExp t) f →
      coeff f t ≠ 0 →
      ∃ a : Fin n → Rat, (∀ i, a i ∈ S i) ∧ eval f a ≠ 0) ∧
    -- (3) Graph Polynomial Ideal Characterization & Alon-Tarsi List-Coloring Theorem
    (∀ (n : Nat) (G : FinGraph n),
      (∀ c : Fin n → Rat, eval (graphPoly G) c ≠ 0 ↔ IsProperColoring G c) ∧
      (∀ S : List Rat, S.Nodup →
        ((¬∃ c : Fin n → Rat, (∀ i, c i ∈ S) ∧ IsProperColoring G c) ↔
          InGridIdeal (fun _ => S) (graphPoly G))) ∧
      (∀ (L : Fin n → List Rat) (t : Fin n → Nat),
        (∀ i, (L i).Nodup) →
        (∀ i, t i < (L i).length) →
        sumExp t = G.edges.length →
        coeff (graphPoly G) t ≠ 0 →
        ∃ c : Fin n → Rat, (∀ i, c i ∈ L i) ∧ IsProperColoring G c)) ∧
    -- (4) Concrete K₃ Witness: non-2-colorable via ideal membership, and (3,2,1)-list-colorable via Alon-Tarsi
    (InGridIdeal (fun _ : Fin 3 => ([0, 1] : List Rat)) (graphPoly graphK3) ∧
      ¬InGridIdeal (fun _ : Fin 3 => ([0, 1, 2] : List Rat)) (graphPoly graphK3) ∧
      ∀ L : Fin 3 → List Rat,
        (∀ i, (L i).Nodup) →
        3 ≤ (L 0).length → 2 ≤ (L 1).length → 1 ≤ (L 2).length →
        ∃ c : Fin 3 → Rat, (∀ i, c i ∈ L i) ∧ IsProperColoring graphK3 c) := by
  sorry

end OMA.S_mo_138346
