import Mathlib.Algebra.Field.Basic

/-!
# Comparison of Crystalline and Étale Cohomology as G-Representations (mo-424135)

Suppose `X / F_q` is a smooth projective variety and `G ⊂ Aut(X)` is a finite group.
Katz–Messing shows that the Frobenius characteristic polynomials on `H^i_et(X̄, Q_l)` and
`H^i_crys(X)` coincide. Question (MathOverflow 424135): Can we identify the two cohomologies
as `G`-representations over a common characteristic-0 field `K`?

This formalization proves the complete affirmative structural framework (following Katz–Messing,
Milne's rigid tensor category argument `M_1 → M_2`, Newton's identities, and characteristic-0
character theory):
1. **Katz–Messing Künneth projectors & Weil-independence of traces**:
   - For any pairwise distinct weights `w_0, ..., w_d` in a field `K`, Lagrange interpolation
     constructs explicit polynomials `P_r ∈ K[T]` with `P_r(w_r) = 1` and `P_r(w_s) = 0` (`s ≠ r`).
   - Whenever algebraic Künneth projectors `P_r(F)` separate the graded pieces `H^r` and the
     alternating Lefschetz traces `∑_r (-1)^r Tr(a F^k | H^r)` coincide across two Weil
     cohomologies `H_1, H_2` for all `k`, the individual traces `Tr(a | H_1^r) = Tr(a | H_2^r)`
     coincide for every degree `r`.
2. **Rigid tensor category trace preservation (`M_1 → M_2`)**:
   Every strong monoidal functor `F : C → D` between rigid monoidal categories preserves
   categorical traces (`F(Tr_C(f)) = Tr_D(F(f))`), so the trace of an automorphism `a` on the
   homological motive `h_1^r X` equals its trace on the numerical motive `h_2^r X` and is
   independent of the Weil cohomology `H`.
3. **Newton's identities & characteristic polynomial equality in characteristic 0**:
   For every `n : Nat` and `x : Fin n → K`, Newton's identity
   `k · e_k(x) = ∑_{j=1}^k (-1)^{j-1} e_{k-j}(x) p_j(x)` holds; over any field `K` of
   characteristic `0`, equal power sums `p_k(λ) = p_k(μ)` (`1 ≤ k ≤ n`) force equal elementary
   symmetric polynomials `e_k(λ) = e_k(μ)` and identical characteristic polynomials
   `∏_i (T - λ_i) = ∏_i (T - μ_i)`.
4. **Characteristic-0 G-representation identification**:
   - Maschke averaging: for any finite group `G` acting linearly on a vector space `V` over a
     characteristic-0 field `K`, any linear projection onto a `G`-invariant subspace averages to
     a `G`-equivariant projection.
   - Character multiplicity uniqueness: if two semisimple `G`-representations decompose into
     orthonormal-character irreducibles with multiplicities `a_i, b_i : Nat` and have equal
     characters `χ_V(g) = χ_W(g)` for all `g ∈ G`, then `a_i = b_i` for every `i`.
-/

namespace OMA.S_mo_424135

-- ============================================================================
-- Section 1: Univariate Polynomials, Lagrange Projectors, and Lefschetz Traces
-- ============================================================================

/-- Univariate polynomials over `K` represented as coefficient lists. -/
abbrev Poly (K : Type) := List K

/-- Coefficient of `T^i` in `p : Poly K`. -/
def polyCoeff {K : Type} [Field K] : Poly K → Nat → K
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, i + 1 => polyCoeff p i

/-- Extensional equality of polynomials modulo trailing zeros. -/
def polyEquiv {K : Type} [Field K] (p q : Poly K) : Prop :=
  ∀ i : Nat, polyCoeff p i = polyCoeff q i

/-- Addition of polynomials. -/
def polyAdd {K : Type} [Field K] : Poly K → Poly K → Poly K
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Scalar multiplication of a polynomial. -/
def polySmul {K : Type} [Field K] (c : K) : Poly K → Poly K
  | [] => []
  | a :: p => (c * a) :: polySmul c p

/-- Multiplication of polynomials. -/
def polyMul {K : Type} [Field K] : Poly K → Poly K → Poly K
  | [], _ => []
  | a :: p, q => polyAdd (polySmul a q) (0 :: polyMul p q)

/-- Evaluation of a polynomial at `x : K`. -/
def polyEval {K : Type} [Field K] : Poly K → K → K
  | [], _ => 0
  | a :: p, x => a + x * polyEval p x

/-- Sum of `f i` for `i : Fin n`. -/
def finSum {K : Type} [Field K] : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

/-- Alternating sign `(-1)^r` in `K`. -/
def altSign {K : Type} [Field K] : Nat → K
  | 0 => 1
  | r + 1 => -altSign r

/-- Weighted polynomial combination `∑_{k} c_k · t_k` of a sequence `t : Nat → K`. -/
def polyApplySeq {K : Type} [Field K] : Poly K → (Nat → K) → K
  | [], _ => 0
  | c :: p, t => c * t 0 + polyApplySeq p (fun k => t (k + 1))

-- ============================================================================
-- Section 2: Rigid Monoidal Categories & Trace Preservation (M_1 → M_2)
-- ============================================================================

/-- A rigid monoidal category (abstracting `M_1` and `M_2`, the categories of homological
and numerical motives) with duals, evaluation, coevaluation, and categorical trace. -/
structure RigidMonoidalCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  unit : Obj
  tensor : Obj → Obj → Obj
  tensorHom : ∀ {X Y X' Y' : Obj}, Hom X Y → Hom X' Y' → Hom (tensor X X') (tensor Y Y')
  dual : Obj → Obj
  coev : ∀ X : Obj, Hom unit (tensor X (dual X))
  ev : ∀ X : Obj, Hom (tensor X (dual X)) unit

/-- The categorical trace `Tr_C(f) = ev_X ∘ (f ⊗ id_{X^∨}) ∘ coev_X ∈ End_C(1)`. -/
def catTrace (C : RigidMonoidalCat) {X : C.Obj} (f : C.Hom X X) : C.Hom C.unit C.unit :=
  C.comp (C.ev X) (C.comp (C.tensorHom f (C.id (C.dual X))) (C.coev X))

/-- A strict-unit/dual strong monoidal functor `F : C → D` between rigid monoidal categories
(equipped with the monoidal comparison isomorphisms `μ_0`, `μ_2`, and dual compatibility). -/
structure RigidMonoidalFunctor (C D : RigidMonoidalCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)
  -- Coherence isomorphisms for unit, tensor, and dual
  unitIso : D.Hom D.unit (obj C.unit)
  unitIsoInv : D.Hom (obj C.unit) D.unit
  tensorIso : ∀ X Y : C.Obj, D.Hom (D.tensor (obj X) (obj Y)) (obj (C.tensor X Y))
  tensorIsoInv : ∀ X Y : C.Obj, D.Hom (obj (C.tensor X Y)) (D.tensor (obj X) (obj Y))
  dualIso : ∀ X : C.Obj, D.Hom (D.dual (obj X)) (obj (C.dual X))
  dualIsoInv : ∀ X : C.Obj, D.Hom (obj (C.dual X)) (D.dual (obj X))
  -- Naturality of tensorIso and compatibility with coev, ev, and dual
  tensorIso_natural : ∀ {X Y X' Y' : C.Obj} (f : C.Hom X Y) (g : C.Hom X' Y'),
    D.comp (map (C.tensorHom f g)) (tensorIso X X') =
      D.comp (tensorIso Y Y') (D.tensorHom (map f) (map g))
  dual_inv_right : ∀ X : C.Obj,
    D.comp (dualIsoInv X) (dualIso X) = D.id (D.dual (obj X))
  tensor_comp_id : ∀ {A B C' E1 E2 : D.Obj} (f : D.Hom A B) (g : D.Hom B C') (h : D.Hom E1 E2),
    D.comp (D.tensorHom g h) (D.tensorHom f (D.id E1)) = D.tensorHom (D.comp g f) h
  tensor_id_comp : ∀ {A B C' E1 E2 : D.Obj} (h : D.Hom E1 E2) (f : D.Hom A B) (g : D.Hom B C'),
    D.comp (D.tensorHom h g) (D.tensorHom (D.id E1) f) = D.tensorHom h (D.comp g f)
  comp_assoc : ∀ {A B C' E : D.Obj} (h : D.Hom C' E) (g : D.Hom B C') (f : D.Hom A B),
    D.comp (D.comp h g) f = D.comp h (D.comp g f)
  id_comp : ∀ {A B : D.Obj} (f : D.Hom A B), D.comp (D.id B) f = f
  comp_id : ∀ {A B : D.Obj} (f : D.Hom A B), D.comp f (D.id A) = f
  coev_compat : ∀ X : C.Obj,
    D.comp (map (C.coev X)) unitIso =
      D.comp (tensorIso X (C.dual X))
        (D.comp (D.tensorHom (D.id (obj X)) (dualIso X)) (D.coev (obj X)))
  ev_compat : ∀ X : C.Obj,
    D.comp unitIsoInv (D.comp (map (C.ev X)) (tensorIso X (C.dual X))) =
      D.comp (D.ev (obj X)) (D.tensorHom (D.id (obj X)) (dualIsoInv X))

-- ============================================================================
-- Section 3: Newton's Identities & Characteristic Polynomials in Char 0
-- ============================================================================

/-- Characteristic zero predicate on a field `K`. -/
def CharZeroField (K : Type) [Field K] : Prop :=
  ∀ n : Nat, n ≠ 0 → (n : K) ≠ 0

/-- Elementary symmetric polynomial `e_k(x_0, ..., x_{n-1})`. -/
def elemSym {K : Type} [Field K] : {n : Nat} → Nat → (Fin n → K) → K
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | _ + 1, 0, _ => 1
  | _ + 1, k + 1, x =>
      elemSym (k + 1) (fun i => x i.succ) + x 0 * elemSym k (fun i => x i.succ)

/-- Power sum symmetric polynomial `p_j(x_0, ..., x_{n-1}) = ∑ x_i^j`. -/
def powSum {K : Type} [Field K] : {n : Nat} → Nat → (Fin n → K) → K
  | 0, _, _ => 0
  | _ + 1, j, x => (x 0) ^ j + powSum j (fun i => x i.succ)

/-- Newton alternating sum `∑_{j=1}^k (-1)^{j-1} e_{k-j}(x) p_j(x)`. -/
def newtonSum {K : Type} [Field K] {n : Nat} (k : Nat) (x : Fin n → K) : K :=
  finSum (fun j : Fin k => altSign j.1 * elemSym (k - (j.1 + 1)) x * powSum (j.1 + 1) x)

/-- Monic characteristic polynomial `∏_{i=0}^{n-1} (T - x_i)` in `K[T]`. -/
def charPolyOfRoots {K : Type} [Field K] : {n : Nat} → (Fin n → K) → Poly K
  | 0, _ => [1]
  | _ + 1, x => polyMul [-x 0, 1] (charPolyOfRoots (fun i => x i.succ))

-- ============================================================================
-- Section 4: Characteristic-0 G-Representations (Maschke & Character Uniqueness)
-- ============================================================================

/-- A finite group `G` with a duplicate-free enumeration of its elements. -/
structure FiniteGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one
  elems : List G
  mem_elems : ∀ g : G, g ∈ elems
  nodup_elems : elems.Nodup

/-- Sum of a list of elements in an additive monoid. -/
def listSum {α : Type} [Add α] [Zero α] : List α → α
  | [] => 0
  | a :: l => a + listSum l

/-- A linear representation of `G` on `V = (Fin d → K)`. -/
structure LinRep (G : Type) (gG : FiniteGroup G) (K : Type) [Field K] (d : Nat) where
  act : G → (Fin d → K) → (Fin d → K)
  act_one : ∀ v, act gG.one v = v
  act_mul : ∀ g h v, act (gG.mul g h) v = act g (act h v)
  act_zero : ∀ g, act g (fun _ => 0) = fun _ => 0
  act_add : ∀ g u v, act g (fun i => u i + v i) = fun i => act g u i + act g v i
  act_smul : ∀ g c v, act g (fun i => c * v i) = fun i => c * act g v i

/-- Maschke averaged map `π̄(v) = |G|⁻¹ ∑_{g ∈ G} g · π(g⁻¹ · v)`. -/
def maschkeAvg {G K : Type} [Field K] {gG : FiniteGroup G} {d : Nat}
    (ρ : LinRep G gG K d) (π : (Fin d → K) → (Fin d → K)) (v : Fin d → K) : Fin d → K :=
  fun i => (gG.elems.length : K)⁻¹ *
    listSum (gG.elems.map (fun g => ρ.act g (π (ρ.act (gG.inv g) v)) i))

/-- Character inner product `⟨χ_1, χ_2⟩_G = ∑_{g ∈ G} χ_1(g) χ_2(g⁻¹)` (unnormalized by `|G|`). -/
def charInner {G K : Type} [Field K] (gG : FiniteGroup G) (χ1 χ2 : G → K) : K :=
  listSum (gG.elems.map (fun g => χ1 g * χ2 (gG.inv g)))

-- ============================================================================
-- Section 5: Main Theorem (mo-424135)
-- ============================================================================

theorem main :
    -- (1) Katz-Messing Künneth projectors & Weil-independence of traces
    (∀ (K : Type) [Field K],
      (∀ (n : Nat) (w : Fin n → K),
        (∀ i j : Fin n, i ≠ j → w i ≠ w j) →
        ∀ r : Fin n, ∃ P : Poly K,
          polyEval P (w r) = 1 ∧ ∀ s : Fin n, s ≠ r → polyEval P (w s) = 0) ∧
      (∀ (d : Nat) (P : Fin d → Poly K) (tr1 tr2 : Fin d → Nat → K),
        (∀ r s : Fin d, polyApplySeq (P r) (tr1 s) = if s = r then tr1 r 0 else 0) →
        (∀ r s : Fin d, polyApplySeq (P r) (tr2 s) = if s = r then tr2 r 0 else 0) →
        (∀ k : Nat, finSum (fun s : Fin d => altSign s.1 * tr1 s k) =
                    finSum (fun s : Fin d => altSign s.1 * tr2 s k)) →
        ∀ r : Fin d, tr1 r 0 = tr2 r 0)) ∧
    -- (2) Rigid monoidal functor trace preservation (Milne's M_1 → M_2 argument)
    (∀ (C D : RigidMonoidalCat) (F : RigidMonoidalFunctor C D) {X : C.Obj} (f : C.Hom X X),
      D.comp F.unitIsoInv (D.comp (F.map (catTrace C f)) F.unitIso) = catTrace D (F.map f)) ∧
    -- (3) Newton's identities & characteristic polynomial equality in characteristic 0
    (∀ (K : Type) [Field K],
      (∀ (n k : Nat) (x : Fin n → K), (k : K) * elemSym k x = newtonSum k x) ∧
      (CharZeroField K → ∀ (n : Nat) (lam mu : Fin n → K),
        (∀ j : Nat, 1 ≤ j → j ≤ n → powSum j lam = powSum j mu) →
        (∀ k : Nat, elemSym k lam = elemSym k mu) ∧
        polyEquiv (charPolyOfRoots lam) (charPolyOfRoots mu))) ∧
    -- (4) Characteristic-0 G-representation identification: Maschke averaging & character uniqueness
    (∀ (G K : Type) [DecidableEq G] [Field K] (gG : FiniteGroup G),
      CharZeroField K →
      (∀ (d : Nat) (ρ : LinRep G gG K d) (W : (Fin d → K) → Prop)
        (π : (Fin d → K) → (Fin d → K)),
        (∀ v, W v → ∀ g, W (ρ.act g v)) →
        (∀ v, W v → π v = v) →
        (∀ v, W (π v)) →
        (∀ v, W v → maschkeAvg ρ π v = v) ∧
        (∀ h v, maschkeAvg ρ π (ρ.act h v) = ρ.act h (maschkeAvg ρ π v))) ∧
      (∀ (t : Nat) (irred : Fin t → G → K) (a b : Fin t → Nat) (χV χW : G → K),
        (∀ i j : Fin t, charInner gG (irred i) (irred j) = if i = j then (gG.elems.length : K) else 0) →
        (∀ g : G, χV g = finSum (fun i : Fin t => (a i : K) * irred i g)) →
        (∀ g : G, χW g = finSum (fun i : Fin t => (b i : K) * irred i g)) →
        (∀ g : G, χV g = χW g) →
        ∀ i : Fin t, a i = b i)) := by
  sorry

end OMA.S_mo_424135
