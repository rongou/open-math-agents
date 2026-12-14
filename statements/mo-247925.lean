import Mathlib.Init

/-!
# Explicit Calculation of the Cartier–Manin Matrix for Smooth Plane Curves (MO 247925)

Formalization of the Stöhr–Voloch algorithm / explicit formula (Stöhr–Voloch 1987,
Theorem 1.1; Manin 1961) for computing the Cartier–Manin matrix `A` of an arbitrary
smooth plane projective curve `C : f(x, y) = 0` of degree `d ≥ 3` over a perfect
field `K` of characteristic `p ≥ 2`:

1. **Genus & Regular Basis**: The canonical basis of holomorphic differentials
   `Ω⁰(C)` is indexed by `regIdxList d = [(r₀, s₀) | r₀ + s₀ + 3 ≤ d]`, which is
   duplicate-free and has length equal to the genus `g = (d - 1)(d - 2) / 2`.
2. **Two-Variable Cartier Operator (`∇` Formula)**: From additivity,
   `p⁻¹`-semilinearity, and the monomial Cartier rule on `Ω²_{K[x,y]}`, the
   two-variable Cartier operator acts on every bounded-degree polynomial `g` by
   `C₂(g dx ∧ dy) = ∇(g) dx ∧ dy`, where
   `∇(g)(i₀, j₀) = g(p(i₀ + 1) - 1, p(j₀ + 1) - 1)^(1/p)`.
3. **Stöhr–Voloch Formula & Preservation of `Ω⁰(C)`**: Via `1/f = f^(p-1)/f^p`
   and Poincaré residue compatibility `C ∘ Res_f = Res_f ∘ C₂`, the Cartier
   operator on `C` satisfies `C((h / f_y) dx) = (∇(f^(p-1) · h) / f_y) dx`
   and maps polynomials of total degree `≤ d - 3` into polynomials of total
   degree `≤ d - 3`.
4. **Explicit Cartier–Manin Matrix**: Defining the `g × g` matrix `A` directly
   from the coefficients of `f^(p-1)` by
   `A((r₀, s₀), (i₀, j₀)) = [x^(p(i₀+1) - (r₀+1)) y^(p(j₀+1) - (s₀+1))](f^(p-1))`
   (and `0` when an exponent is negative), every basis differential `ω_{r₀,s₀}`
   satisfies Manin's identity `C(ω_{r₀,s₀}) = ∑_{(i₀,j₀)} A((r₀,s₀), (i₀,j₀))^(1/p) · ω_{i₀,j₀}`.
-/

namespace OMA.S_mo_247925

/-- Duplicate-free predicate on a list. -/
def ListNoDup {α : Type} : List α → Prop
  | [] => True
  | a :: l => a ∉ l ∧ ListNoDup l

/-- A perfect field `K` of characteristic `p ≥ 2` equipped with the Frobenius
automorphism `frob : a ↦ a^p` and its inverse `frobInv : a ↦ a^(1/p)`. -/
structure PerfectCharPField where
  El : Type
  zero : El
  one : El
  add : El → El → El
  neg : El → El
  mul : El → El → El
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  p : Nat
  hp : 2 ≤ p
  frob : El → El
  frobInv : El → El
  frob_frobInv : ∀ a, frob (frobInv a) = a
  frobInv_frob : ∀ a, frobInv (frob a) = a
  frob_zero : frob zero = zero
  frob_one : frob one = one
  frob_add : ∀ a b, frob (add a b) = add (frob a) (frob b)
  frob_mul : ∀ a b, frob (mul a b) = mul (frob a) (frob b)

/-- Finite sum in `K` over `Fin n`. -/
def kFinSum (K : PerfectCharPField) : {n : Nat} → (Fin n → K.El) → K.El
  | 0, _ => K.zero
  | _ + 1, f => K.add (kFinSum K (fun i => f i.castSucc)) (f (Fin.last _))

/-- Bivariate polynomial `∑_{u,v} P u v · x^u y^v` over `K`. -/
abbrev Poly2 (K : PerfectCharPField) := Nat → Nat → K.El

/-- Total-degree bound `deg(P) ≤ D`. -/
def HasDeg (K : PerfectCharPField) (P : Poly2 K) (D : Nat) : Prop :=
  ∀ u v : Nat, D < u + v → P u v = K.zero

/-- Constant polynomial `1`. -/
def polyOne (K : PerfectCharPField) : Poly2 K :=
  fun u v => if u = 0 ∧ v = 0 then K.one else K.zero

/-- Monomial `x^a y^b`. -/
def polyMonomial (K : PerfectCharPField) (a b : Nat) : Poly2 K :=
  fun u v => if u = a ∧ v = b then K.one else K.zero

/-- Bivariate polynomial multiplication (Cauchy product). -/
def polyMul (K : PerfectCharPField) (P Q : Poly2 K) : Poly2 K :=
  fun u v =>
    kFinSum K (fun a : Fin (u + 1) =>
      kFinSum K (fun b : Fin (v + 1) =>
        K.mul (P a.val b.val) (Q (u - a.val) (v - b.val))))

/-- Polynomial power `P^k`. -/
def polyPow (K : PerfectCharPField) (P : Poly2 K) : Nat → Poly2 K
  | 0 => polyOne K
  | k + 1 => polyMul K P (polyPow K P k)

/-- The Stöhr–Voloch `∇` extraction operator on bivariate polynomials:
`∇(P)(i₀, j₀) = P(p(i₀ + 1) - 1, p(j₀ + 1) - 1)^(1/p)`. -/
def nabla (K : PerfectCharPField) (P : Poly2 K) : Poly2 K :=
  fun i0 j0 => K.frobInv (P (K.p * (i0 + 1) - 1) (K.p * (j0 + 1) - 1))

/-- Explicit list of basis indices `(r₀, s₀)` for `Ω⁰(C)` on a smooth plane
curve of degree `d`, corresponding to `x^{r₀} y^{s₀} dx / f_y` with
`r₀ + s₀ + 3 ≤ d`. -/
def regIdxList : Nat → List (Nat × Nat)
  | 0 => []
  | 1 => []
  | 2 => []
  | d + 3 =>
    regIdxList (d + 2) ++ List.ofFn (fun i : Fin (d + 1) => (i.val, d - i.val))

/-- Finite sum in an additive monoid over a list. -/
def listSum {α M : Type} (z : M) (add : M → M → M) (f : α → M) : List α → M
  | [] => z
  | a :: t => add (f a) (listSum z add f t)

/--
A smooth plane curve `C : f(x, y) = 0` of degree `d ≥ 3` over `K`, together with:
- its `K`-vector space of 1-forms `Diff` and Cartier operator `cartier : Diff → Diff`,
- the ambient `K`-vector space of rational 2-forms `Form2` and 2-variable Cartier
  operator `cartier2 : Form2 → Form2`,
- the Poincaré residue `resF : Form2 → Diff` commuting with Cartier (`resF ∘ C₂ = C ∘ resF`),
- the polynomial 2-form map `polyForm2 : Poly2 K → Form2` (`g ↦ g dx ∧ dy`) and
  `divF : Poly2 K → Form2` (`g ↦ (g / f) dx ∧ dy`) with `divF h = divFP (f^(p-1) · h)`
  (representing `1 / f = f^(p-1) / f^p`),
- the standard monomial Cartier rule on `Ω²_{K[x,y]}`.
-/
structure PlaneCurveCartier (K : PerfectCharPField) (d : Nat) where
  f : Poly2 K
  f_deg : HasDeg K f d
  /-- Space of differentials `Ω¹(K(C))`. -/
  Diff : Type
  dZero : Diff
  dAdd : Diff → Diff → Diff
  dSmul : K.El → Diff → Diff
  dAdd_assoc : ∀ ω1 ω2 ω3, dAdd (dAdd ω1 ω2) ω3 = dAdd ω1 (dAdd ω2 ω3)
  dAdd_comm : ∀ ω1 ω2, dAdd ω1 ω2 = dAdd ω2 ω1
  dZero_add : ∀ ω, dAdd dZero ω = ω
  dAdd_zero : ∀ ω, dAdd ω dZero = ω
  dSmul_zero_scalar : ∀ ω, dSmul K.zero ω = dZero
  dSmul_one : ∀ ω, dSmul K.one ω = ω
  dSmul_add : ∀ a ω1 ω2, dSmul a (dAdd ω1 ω2) = dAdd (dSmul a ω1) (dSmul a ω2)
  /-- Cartier operator `C : Ω¹(K(C)) → Ω¹(K(C))`. -/
  cartier : Diff → Diff
  /-- Space of rational 2-forms `Ω²(K(x, y))`. -/
  Form2 : Type
  f2Zero : Form2
  f2Add : Form2 → Form2 → Form2
  f2Smul : K.El → Form2 → Form2
  f2Add_assoc : ∀ η1 η2 η3, f2Add (f2Add η1 η2) η3 = f2Add η1 (f2Add η2 η3)
  f2Zero_add : ∀ η, f2Add f2Zero η = η
  f2Add_zero : ∀ η, f2Add η f2Zero = η
  f2Smul_zero_scalar : ∀ η, f2Smul K.zero η = f2Zero
  f2Smul_zero_vec : ∀ a, f2Smul a f2Zero = f2Zero
  /-- Two-variable Cartier operator `C₂` (additive and `p⁻¹`-semilinear). -/
  cartier2 : Form2 → Form2
  cartier2_zero : cartier2 f2Zero = f2Zero
  cartier2_add : ∀ η1 η2, cartier2 (f2Add η1 η2) = f2Add (cartier2 η1) (cartier2 η2)
  cartier2_smul : ∀ a η, cartier2 (f2Smul a η) = f2Smul (K.frobInv a) (cartier2 η)
  /-- Polynomial 2-forms `g ↦ g dx ∧ dy`, `divF : g ↦ (g/f) dx ∧ dy`,
  `divFP : g ↦ (g/f^p) dx ∧ dy`, and Poincaré residue `resF`. -/
  polyForm2 : Poly2 K → Form2
  polyForm2_congr : ∀ {P Q}, (∀ u v, P u v = Q u v) → polyForm2 P = polyForm2 Q
  polyForm2_expand : ∀ (P : Poly2 K) (D : Nat), HasDeg K P D →
    polyForm2 P =
      listSum f2Zero f2Add
        (fun u : Nat =>
          listSum f2Zero f2Add
            (fun v : Nat => f2Smul (P u v) (polyForm2 (polyMonomial K u v)))
            (List.range (D + 1)))
        (List.range (D + 1))
  cartier2_monomial : ∀ u v : Nat,
    cartier2 (polyForm2 (polyMonomial K u v)) =
      if (u + 1) % K.p = 0 ∧ (v + 1) % K.p = 0 then
        polyForm2 (polyMonomial K ((u + 1) / K.p - 1) ((v + 1) / K.p - 1))
      else
        f2Zero
  divF : Poly2 K → Form2
  divFP : Poly2 K → Form2
  divF_congr : ∀ {P Q}, (∀ u v, P u v = Q u v) → divF P = divF Q
  divF_expand : ∀ (P : Poly2 K) (D : Nat), HasDeg K P D →
    divF P =
      listSum f2Zero f2Add
        (fun u : Nat =>
          listSum f2Zero f2Add
            (fun v : Nat => f2Smul (P u v) (divF (polyMonomial K u v)))
            (List.range (D + 1)))
        (List.range (D + 1))
  divF_eq_divFP : ∀ h : Poly2 K, divF h = divFP (polyMul K (polyPow K f (K.p - 1)) h)
  cartier2_divFP : ∀ g h : Poly2 K,
    cartier2 (polyForm2 g) = polyForm2 h → cartier2 (divFP g) = divF h
  resF : Form2 → Diff
  resF_zero : resF f2Zero = dZero
  resF_add : ∀ η1 η2, resF (f2Add η1 η2) = dAdd (resF η1) (resF η2)
  resF_smul : ∀ a η, resF (f2Smul a η) = dSmul a (resF η)
  resF_cartier2 : ∀ η, resF (cartier2 η) = cartier (resF η)

/-- Explicit Stöhr–Voloch Cartier–Manin matrix entry `A((r₀, s₀), (i₀, j₀))`:
the coefficient of `x^{p(i₀+1) - (r₀+1)} y^{p(j₀+1) - (s₀+1)}` in `f^{p-1}`
(or `0` if either exponent is negative). -/
def cartierManinEntry (K : PerfectCharPField) (f : Poly2 K)
    (r i : Nat × Nat) : K.El :=
  if r.1 + 1 ≤ K.p * (i.1 + 1) ∧ r.2 + 1 ≤ K.p * (i.2 + 1) then
    polyPow K f (K.p - 1) (K.p * (i.1 + 1) - (r.1 + 1)) (K.p * (i.2 + 1) - (r.2 + 1))
  else
    K.zero

/--
**Main Theorem (MO 247925 / Stöhr–Voloch Formula for the Cartier–Manin Matrix)**:
For every perfect field `K` of characteristic `p ≥ 2`, degree `d ≥ 3`, and
smooth plane curve `C : f(x, y) = 0` of degree `d`:
1. **Genus & Regular Basis**: `regIdxList d` is duplicate-free, contains precisely
   the pairs `(r₀, s₀)` with `r₀ + s₀ + 3 ≤ d`, and has length `(d - 1) * (d - 2) / 2`.
2. **Stöhr–Voloch Formula & Preservation of `Ω⁰(C)`**: For every polynomial `h`
   of total degree `≤ d - 3`, `∇(f^{p-1} · h)` has total degree `≤ d - 3`, and
   `C(resF(divF h)) = resF(divF (∇(f^{p-1} · h)))`.
3. **Explicit Cartier–Manin Matrix**: For every basis index `r ∈ regIdxList d`,
   the basis differential `ω_r = resF(divF(x^{r.1} y^{r.2}))` satisfies
   `C(ω_r) = ∑_{i ∈ regIdxList d} (cartierManinEntry K C.f r i)^(1/p) · ω_i`.
-/
theorem main :
    ∀ (K : PerfectCharPField) (d : Nat) (_hd : 3 ≤ d) (C : PlaneCurveCartier K d),
      (ListNoDup (regIdxList d) ∧
       (∀ r : Nat × Nat, r ∈ regIdxList d ↔ r.1 + r.2 + 3 ≤ d) ∧
       (regIdxList d).length = (d - 1) * (d - 2) / 2) ∧
      (∀ (h : Poly2 K), HasDeg K h (d - 3) →
        HasDeg K (nabla K (polyMul K (polyPow K C.f (K.p - 1)) h)) (d - 3) ∧
        C.cartier (C.resF (C.divF h)) =
          C.resF (C.divF (nabla K (polyMul K (polyPow K C.f (K.p - 1)) h)))) ∧
      (∀ r : Nat × Nat, r ∈ regIdxList d →
        C.cartier (C.resF (C.divF (polyMonomial K r.1 r.2))) =
          listSum C.dZero C.dAdd
            (fun i => C.dSmul (K.frobInv (cartierManinEntry K C.f r i))
              (C.resF (C.divF (polyMonomial K i.1 i.2))))
            (regIdxList d)) := by
  sorry

end OMA.S_mo_247925
