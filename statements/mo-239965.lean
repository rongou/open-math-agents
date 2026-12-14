import Mathlib.Algebra.Ring.Defs

/-!
# Künneth Decomposition of the Relative Diagonal of a Projective Bundle (`mo-239965`)

Let `R` be a commutative ring (representing `CH*(B)` or `H^{2*}(B, Q)` of a base `B`),
let `r ≥ 1` be the rank of a vector bundle `E → B` with Chern classes
`c_0 = 1, c_1, ..., c_r ∈ R`, and let
`f(h) = h^r + c_1 h^{r-1} + ... + c_r ∈ R[h]` be its Chern polynomial.

We formalize:
1. Existence over any commutative ring `R` (hence for both the Chow ring `CH*` and
   cohomology `H^{2*}`) of the projective bundle algebra `A = R[h]/(f(h))`, the
   relative fiber product algebra `A_2 = R[h_1, h_2]/(f(h_1), f(h_2)) ≅ A ⊗_R A`,
   and the fiberwise and relative Gysin pushforward maps `π_*`, `pr_{1*}`, `pr_{2*}`.
2. For any realization of `A`, `A_2`, and their Gysin pushforwards, the explicit
   Künneth decomposition of the relative diagonal class:
   `Δ = ∑_{i + j ≤ r - 1} c_{r - 1 - i - j} h_1^i h_2^j ∈ A_2`,
   its characterization and uniqueness via diagonal annihilation and the projection
   formula, its identification with `∑_{i=0}^{r-1} h_1^i pr_2*(c_{r-1-i}(Q))` for
   the tautological quotient bundle `Q`, fiberwise Poincaré dual-basis orthogonality
   `π_*(h^i c_{r-1-j}(Q)) = δ_{i,j}`, and its diagonal pullback
   `δ*(Δ) = f'(h) = c_{r-1}(T_{χ/B})` with `π_*(δ*(Δ)) = r`.
-/

namespace OMA.S_mo_239965

/-- Finite sum over `Fin n` in a commutative ring. -/
def finSum {R : Type} [CommRing R] : ∀ {n : Nat}, (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

/-- A commutative `R`-algebra given by a commutative ring and a structure map `R → A`. -/
structure CommRAlg (R : Type) [CommRing R] where
  carrier : Type
  instCommRing : CommRing carrier
  algebraMap : R → carrier
  map_zero : algebraMap 0 = 0
  map_one : algebraMap 1 = 1
  map_add : ∀ a b, algebraMap (a + b) = algebraMap a + algebraMap b
  map_mul : ∀ a b, algebraMap (a * b) = algebraMap a * algebraMap b

instance instCommRingCommRAlg {R : Type} [CommRing R] (A : CommRAlg R) : CommRing A.carrier := A.instCommRing

/-- A morphism of commutative `R`-algebras. -/
structure RAlgHom {R : Type} [CommRing R] (A B : CommRAlg R) where
  toFun : A.carrier → B.carrier
  map_one : toFun 1 = 1
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul : ∀ x y, toFun (x * y) = toFun x * toFun y
  commutes : ∀ a, toFun (A.algebraMap a) = B.algebraMap a

/-- Evaluation of the monic Chern polynomial `f(x) = ∑_{k=0}^r c_{r-k} x^k` in an `R`-algebra. -/
def evalChernPoly {R : Type} [CommRing R] {r : Nat} (c : Fin (r + 1) → R)
    (A : CommRAlg R) (x : A.carrier) : A.carrier :=
  finSum (fun k : Fin (r + 1) => A.algebraMap (c ⟨r - k.val, by omega⟩) * x ^ k.val)

/-- Universal property and free rank-`r` basis of the projective bundle algebra
    `A ≅ R[h]/(f(h))` (representing `CH*(P(E))` or `H^{2*}(P(E), Q)`). -/
structure IsProjBundleRing (R : Type) [CommRing R] (r : Nat) (c : Fin (r + 1) → R)
    (A : CommRAlg R) (h : A.carrier) : Prop where
  chern_rel : evalChernPoly c A h = 0
  univ : ∀ (S : CommRAlg R) (s : S.carrier), evalChernPoly c S s = 0 →
    ∃ φ : RAlgHom A S, φ.toFun h = s ∧
      ∀ ψ : RAlgHom A S, ψ.toFun h = s → ∀ x, ψ.toFun x = φ.toFun x
  basis_repr : ∀ x : A.carrier, ∃ a : Fin r → R,
    x = finSum (fun i : Fin r => A.algebraMap (a i) * h ^ i.val) ∧
    ∀ b : Fin r → R,
      x = finSum (fun i : Fin r => A.algebraMap (b i) * h ^ i.val) → ∀ i, b i = a i

/-- Universal property and Künneth basis of the relative fiber product algebra
    `A_2 ≅ R[h_1, h_2]/(f(h_1), f(h_2)) ≅ A ⊗_R A` (representing `CH*(χ ×_B χ)` or `H^{2*}(χ ×_B χ, Q)`). -/
structure IsRelProdRing (R : Type) [CommRing R] (r : Nat) (c : Fin (r + 1) → R)
    (A : CommRAlg R) (h : A.carrier)
    (A2 : CommRAlg R) (h1 h2 : A2.carrier)
    (pr1 pr2 : RAlgHom A A2) : Prop where
  pr1_h : pr1.toFun h = h1
  pr2_h : pr2.toFun h = h2
  chern_rel1 : evalChernPoly c A2 h1 = 0
  chern_rel2 : evalChernPoly c A2 h2 = 0
  univ : ∀ (S : CommRAlg R) (s1 s2 : S.carrier),
    evalChernPoly c S s1 = 0 → evalChernPoly c S s2 = 0 →
    ∃ φ : RAlgHom A2 S, φ.toFun h1 = s1 ∧ φ.toFun h2 = s2 ∧
      ∀ ψ : RAlgHom A2 S, ψ.toFun h1 = s1 → ψ.toFun h2 = s2 → ∀ x, ψ.toFun x = φ.toFun x
  kunneth_basis : ∀ x : A2.carrier, ∃ a : Fin r → Fin r → R,
    x = finSum (fun i : Fin r =>
          finSum (fun j : Fin r => A2.algebraMap (a i j) * h1 ^ i.val * h2 ^ j.val)) ∧
    ∀ b : Fin r → Fin r → R,
      x = finSum (fun i : Fin r =>
            finSum (fun j : Fin r => A2.algebraMap (b i j) * h1 ^ i.val * h2 ^ j.val)) →
      ∀ i j, b i j = a i j

/-- Fiberwise Gysin pushforward `π_* : A → R` normalized by `π_*(h^k) = δ_{k, r-1}` for `k < r`. -/
structure IsFiberPushforward (R : Type) [CommRing R] (r : Nat)
    (A : CommRAlg R) (h : A.carrier) (push : A.carrier → R) : Prop where
  map_add : ∀ x y, push (x + y) = push x + push y
  map_smul : ∀ a x, push (A.algebraMap a * x) = a * push x
  push_pow : ∀ k : Fin r, push (h ^ k.val) = if k.val = r - 1 then 1 else 0

/-- Relative Gysin pushforward `pr_{2*} = π_* ⊗ id_A : A_2 → A` along the second projection. -/
structure IsRelPushforward2 (R : Type) [CommRing R] (r : Nat)
    (A : CommRAlg R) (A2 : CommRAlg R) (h1 : A2.carrier)
    (pr2 : RAlgHom A A2) (push2 : A2.carrier → A.carrier) : Prop where
  map_add : ∀ x y, push2 (x + y) = push2 x + push2 y
  proj_formula : ∀ y x, push2 (pr2.toFun y * x) = y * push2 x
  push_pow : ∀ k : Fin r, push2 (h1 ^ k.val) = if k.val = r - 1 then 1 else 0

/-- Relative Gysin pushforward `pr_{1*} = id_A ⊗ π_* : A_2 → A` along the first projection. -/
structure IsRelPushforward1 (R : Type) [CommRing R] (r : Nat)
    (A : CommRAlg R) (A2 : CommRAlg R) (h2 : A2.carrier)
    (pr1 : RAlgHom A A2) (push1 : A2.carrier → A.carrier) : Prop where
  map_add : ∀ x y, push1 (x + y) = push1 x + push1 y
  proj_formula : ∀ y x, push1 (pr1.toFun y * x) = y * push1 x
  push_pow : ∀ k : Fin r, push1 (h2 ^ k.val) = if k.val = r - 1 then 1 else 0

/-- The `m`-th Chern class `c_m(Q) = ∑_{j=0}^m c_{m-j} h^j` of the tautological quotient bundle
    `0 → O(-1) → π*E → Q → 0` on `P(E)`. -/
def quotChernClass {R : Type} [CommRing R] {r : Nat} (c : Fin (r + 1) → R)
    (A : CommRAlg R) (h : A.carrier) (m : Fin r) : A.carrier :=
  finSum (fun j : Fin (m.val + 1) =>
    A.algebraMap (c ⟨m.val - j.val, by omega⟩) * h ^ j.val)

/-- The `(i, j)`-th Künneth coefficient of the relative diagonal class `Δ_χ`:
    `c_{r - 1 - i - j}` when `i + j ≤ r - 1`, and `0` otherwise. -/
def relDiagCoeff {R : Type} [CommRing R] {r : Nat} (c : Fin (r + 1) → R)
    (i j : Fin r) : R :=
  if h : i.val + j.val ≤ r - 1 then
    c ⟨r - 1 - (i.val + j.val), by omega⟩
  else 0

/-- Explicit Künneth decomposition of the relative diagonal class
    `Δ_χ = ∑_{i+j ≤ r-1} c_{r-1-i-j} h_1^i h_2^j ∈ A_2`. -/
def relDiagClass {R : Type} [CommRing R] {r : Nat} (c : Fin (r + 1) → R)
    (A2 : CommRAlg R) (h1 h2 : A2.carrier) : A2.carrier :=
  finSum (fun i : Fin r =>
    finSum (fun j : Fin r =>
      A2.algebraMap (relDiagCoeff c i j) * h1 ^ i.val * h2 ^ j.val))

/-- Formal derivative `f'(h) = ∑_{k=0}^{r-1} (r - k) c_k h^{r-1-k}` (top Chern class `c_{r-1}(T_{χ/B})`). -/
def chernPolyDeriv {R : Type} [CommRing R] {r : Nat} (c : Fin (r + 1) → R)
    (A : CommRAlg R) (h : A.carrier) : A.carrier :=
  finSum (fun k : Fin r =>
    A.algebraMap ((r - k.val : Nat) * c ⟨k.val, by omega⟩) * h ^ (r - 1 - k.val))

/-- Complete Künneth decomposition and characterization of the relative diagonal
    of a rank-`r` projective bundle over any commutative ring `R`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (r : Nat) (hr : 1 ≤ r),
    ∀ (c : Fin (r + 1) → R), c ⟨0, by omega⟩ = 1 →
      -- Part 1: Existence of `A = R[h]/(f(h))`, `A_2 = R[h_1, h_2]/(f(h_1), f(h_2))`,
      -- and the fiberwise/relative Gysin pushforwards over any commutative ring `R`
      -- (hence integrally for Chow rings as well as rational cohomology).
      (∃ (A : CommRAlg R) (h : A.carrier)
         (A2 : CommRAlg R) (h1 h2 : A2.carrier)
         (pr1 pr2 : RAlgHom A A2)
         (push : A.carrier → R)
         (push1 push2 : A2.carrier → A.carrier),
         IsProjBundleRing R r c A h ∧
         IsRelProdRing R r c A h A2 h1 h2 pr1 pr2 ∧
         IsFiberPushforward R r A h push ∧
         IsRelPushforward1 R r A A2 h2 pr1 push1 ∧
         IsRelPushforward2 R r A A2 h1 pr2 push2) ∧
      -- Part 2: Universal Künneth decomposition, characterization, uniqueness,
      -- quotient-bundle formula, dual-basis orthogonality, and diagonal pullback.
      (∀ (A : CommRAlg R) (h : A.carrier)
         (A2 : CommRAlg R) (h1 h2 : A2.carrier)
         (pr1 pr2 : RAlgHom A A2)
         (push : A.carrier → R)
         (push1 push2 : A2.carrier → A.carrier),
         IsProjBundleRing R r c A h →
         IsRelProdRing R r c A h A2 h1 h2 pr1 pr2 →
         IsFiberPushforward R r A h push →
         IsRelPushforward1 R r A A2 h2 pr1 push1 →
         IsRelPushforward2 R r A A2 h1 pr2 push2 →
         let Δ := relDiagClass c A2 h1 h2
         -- (a) Diagonal ideal annihilation: `(pr_1*(x) - pr_2*(x)) * Δ = 0` for all `x ∈ A`.
         (∀ x : A.carrier, (pr1.toFun x - pr2.toFun x) * Δ = 0) ∧
         -- (b) Reproducing kernel / projection formula on both factors.
         (∀ x : A.carrier, push2 (pr1.toFun x * Δ) = x ∧ push1 (pr2.toFun x * Δ) = x) ∧
         -- (c) Uniqueness from the reproducing kernel or from diagonal annihilation + normalization.
         (∀ Δ' : A2.carrier,
           ((∀ x : A.carrier, push2 (pr1.toFun x * Δ') = x) ∨
            ((h1 - h2) * Δ' = 0 ∧ push2 Δ' = 1)) → Δ' = Δ) ∧
         -- (d) Tautological quotient bundle Whitney relations and top Chern class formula.
         (quotChernClass c A h ⟨0, by omega⟩ = 1 ∧
          (∀ m : Fin r, (hm : 1 ≤ m.val) →
            quotChernClass c A h m - h * quotChernClass c A h ⟨m.val - 1, by omega⟩ =
              A.algebraMap (c ⟨m.val, by omega⟩)) ∧
          h * quotChernClass c A h ⟨r - 1, by omega⟩ + A.algebraMap (c ⟨r, by omega⟩) = 0 ∧
          Δ = finSum (fun i : Fin r =>
                h1 ^ i.val * pr2.toFun (quotChernClass c A h ⟨r - 1 - i.val, by omega⟩)) ∧
          Δ = finSum (fun i : Fin r =>
                pr1.toFun (quotChernClass c A h ⟨r - 1 - i.val, by omega⟩) * h2 ^ i.val)) ∧
         -- (e) Fiberwise Poincaré / Frobenius dual-basis orthogonality.
         (∀ i j : Fin r,
           push (h ^ i.val * quotChernClass c A h ⟨r - 1 - j.val, by omega⟩) =
             if i = j then 1 else 0) ∧
         -- (f) Diagonal pullback `δ*(Δ) = f'(h) = c_{r-1}(T_{χ/B})` and `π_*(δ*(Δ)) = r`.
         (∀ δ : RAlgHom A2 A, δ.toFun h1 = h → δ.toFun h2 = h →
           δ.toFun Δ = chernPolyDeriv c A h ∧ push (δ.toFun Δ) = (r : R))) := by
  sorry

end OMA.S_mo_239965
