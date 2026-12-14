import Mathlib.Logic.Basic

/-!
# Embedding Quantum SL(2) into the Quantum Matrices (MO-50867)

Let `O_q(M_2)` be the algebra of `2 × 2` quantum matrices with generators `a, b, c, d`
and Manin relations `ab = qba`, `ac = qca`, `bd = qdb`, `cd = qdc`, `bc = cb`,
`ad - da = (q - q⁻¹)bc`, and let `O_q(SL_2) = O_q(M_2) / (det_q - 1)` where
`det_q = ad - qbc`. We formalize the complete answer to whether `O_q(SL_2)` embeds
canonically into `O_q(M_2)`:

1. **Algebraic Obstruction for `q ≠ 1`**: In any connected `ℕ`-graded domain over an
   integral domain `R` with `q ≠ 1` (in particular `O_q(M_2)`), every quadruple
   `(A, B, C, D)` satisfying the Manin `q`-commutation relations and `AD - qBC = 1`
   lies purely in the degree-`0` scalar subalgebra `R · 1` (either `B = C = 0` with
   `a₀ d₀ = 1`, or `A = D = 0` with `-q b₀ c₀ = 1`). Hence no non-scalar (and no
   injective) unital algebra map `O_q(SL_2) → O_q(M_2)` exists for `q ≠ 1`.
2. **Sharpness at `q = 1`**: At `q = 1`, non-scalar unital algebra maps
   `O_1(SL_2) → O_1(M_2)` do exist (explicitly `A = 1, B = b, C = 0, D = 1` in `ℤ[b]`).
3. **Canonical PBW Linear Section vs. Non-Subcoalgebra Failure**: On the PBW monomial
   basis `ℕ⁴` of `O_q(M_2)`, `(m, (i, j, k, l)) ↦ (i + m, j, k, l + m)` gives a
   canonical bijection `ℕ × B_SL ≃ ℕ⁴` (`O_q(M_2) ≅ ⊕_m det_q^m · V_PBW`), yielding a
   canonical linear section of `π : O_q(M_2) ↠ O_q(SL_2)`. However, `V_PBW` is not a
   subcoalgebra: in `O_q(M_2)_2`, the `(ad, bc)`-coefficient of `Δ(bc)` is `1 ≠ 0`.
4. **Canonical Coalgebra / Peter–Weyl Embedding & Exact `1 + q² ≠ 0` Threshold**:
   On the explicit `10`-dimensional degree-`2` coalgebra `O_q(M_2)_2` over any
   commutative ring `R` with unit `q`:
   - `det_q = ad - qbc` is group-like (`Δ(det_q) = det_q ⊗ det_q`, `ε(det_q) = 1`);
   - `C_2 = ker(v ↦ v_ad - q v_bc)` is a `9`-dimensional subcoalgebra;
   - when `1 + q²` is invertible, `O_q(M_2)_2 = C_2 ⊕ R · det_q` as subcoalgebras and
     `σ_coalg(bc) = (1 + q²)⁻¹ (q · ad + bc - q · 1)` splits `π`, preserves `ε`, and
     lands in `C_2 ⊕ C_0`;
   - when `1 + q² = 0` (and `1 ≠ 0`), no linear functional `ψ` with `ψ(det_q) = 1`
     has `ker ψ` a subcoalgebra of `O_q(M_2)_2`;
   - for all `n : ℕ`, `6 · ∑_{k=0}^{⌊n/2⌋} (n - 2k + 1)² = (n + 3)(n + 2)(n + 1)`,
     matching `O_q(M_2)_n ≅ ⊕_{0 ≤ 2k ≤ n} det_q^k · C_{n - 2k}`.
-/

namespace OMA.S_mo_50867

/-- Commutative ring axioms on `(R, radd, rmul, rneg, rzero, rone)`. -/
def IsCommRing (R : Type) (radd rmul : R → R → R) (rneg : R → R) (rzero rone : R) : Prop :=
  (∀ x y z, radd (radd x y) z = radd x (radd y z)) ∧
  (∀ x y, radd x y = radd y x) ∧
  (∀ x, radd rzero x = x) ∧
  (∀ x, radd (rneg x) x = rzero) ∧
  (∀ x y z, rmul (rmul x y) z = rmul x (rmul y z)) ∧
  (∀ x y, rmul x y = rmul y x) ∧
  (∀ x, rmul rone x = x) ∧
  (∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z))

/-- Integral domain axioms: commutative ring with `1 ≠ 0` and no zero divisors. -/
def IsIntegralDomain (R : Type) (radd rmul : R → R → R) (rneg : R → R) (rzero rone : R) : Prop :=
  IsCommRing R radd rmul rneg rzero rone ∧
  rone ≠ rzero ∧
  (∀ x y, rmul x y = rzero → x = rzero ∨ y = rzero)

/-- Subtraction in a ring `(radd, rneg)`. -/
def rsub {R : Type} (radd : R → R → R) (rneg : R → R) (x y : R) : R :=
  radd x (rneg y)

/-- Connected `ℕ`-graded domain axioms for an `R`-algebra whose elements are sequences
`Nat → V` (homogeneous degree components) with degree-`0` scalar extraction `c0`. -/
def IsConnectedGradedDomain {R V : Type}
    (radd rmul : R → R → R) (rneg : R → R) (rzero rone : R)
    (vzero : V) (vadd : V → V → V) (vneg : V → V) (smul : R → V → V)
    (gmul : (Nat → V) → (Nat → V) → (Nat → V))
    (gone : Nat → V) (c0 : (Nat → V) → R) : Prop :=
  -- V is an abelian group / torsion-free R-module
  (∀ v, vadd vzero v = v) ∧
  (∀ v, vadd (vneg v) v = vzero) ∧
  (∀ u v w, vadd (vadd u v) w = vadd u (vadd v w)) ∧
  (∀ r s v, smul (radd r s) v = vadd (smul r v) (smul s v)) ∧
  (∀ r s v, smul (rmul r s) v = smul r (smul s v)) ∧
  (∀ v, smul rone v = v) ∧
  (∀ r v, smul (rneg r) v = vneg (smul r v)) ∧
  (∀ r v, smul r v = vzero → r = rzero ∨ v = vzero) ∧
  -- Degree-0 scalar behavior
  (c0 gone = rone) ∧
  (∀ m, 1 ≤ m → gone m = vzero) ∧
  (∀ x, c0 x = rzero ↔ x 0 = vzero) ∧
  (∀ x y, c0 (gmul x y) = rmul (c0 x) (c0 y)) ∧
  (∀ r x, c0 (fun m => smul r (x m)) = rmul r (c0 x)) ∧
  (∀ x y, c0 (fun m => vadd (x m) (y m)) = radd (c0 x) (c0 y)) ∧
  (∀ x, c0 (fun m => vneg (x m)) = rneg (c0 x)) ∧
  -- Lowest-degree multiplication by a degree-0 scalar
  (∀ x y m, (∀ k, k < m → y k = vzero) → gmul x y m = smul (c0 x) (y m)) ∧
  (∀ x y m, (∀ k, k < m → y k = vzero) → gmul y x m = smul (c0 x) (y m)) ∧
  -- Multiplication by zero graded element vanishes
  (∀ x y, (∀ m, y m = vzero) → ∀ m, gmul x y m = vzero) ∧
  (∀ x y, (∀ m, x m = vzero) → ∀ m, gmul x y m = vzero) ∧
  -- Top-degree domain property for finitely supported elements
  (∀ x y dx dy,
    x dx ≠ vzero → (∀ k, dx < k → x k = vzero) →
    y dy ≠ vzero → (∀ k, dy < k → y k = vzero) →
    gmul x y (dx + dy) ≠ vzero)

/-- Finite support predicate for an `ℕ`-graded element. -/
def HasFiniteSupport {V : Type} (vzero : V) (x : Nat → V) : Prop :=
  ∃ N : Nat, ∀ k : Nat, N < k → x k = vzero

/-- Polynomial multiplication in `ℤ[b]` (coefficients `Nat → Int`). -/
def polyMulAux (f g : Nat → Int) (n : Nat) : Nat → Int
  | 0 => f 0 * g n
  | k + 1 => polyMulAux f g n k + f (k + 1) * g (n - (k + 1))

/-- Degree-`n` coefficient of product in `ℤ[b]`. -/
def polyMul (f g : Nat → Int) (n : Nat) : Int := polyMulAux f g n n

/-- Constant polynomial `1` in `ℤ[b]`. -/
def polyOne : Nat → Int
  | 0 => 1
  | _ + 1 => 0

/-- Linear polynomial `b` in `ℤ[b]`. -/
def polyB : Nat → Int
  | 1 => 1
  | _ => 0

/-- Zero polynomial `0` in `ℤ[b]`. -/
def polyZero : Nat → Int := fun _ => 0

/-- PBW normal-form splitting map `ℕ × B_SL → ℕ⁴`, `(m, (i, j, k, l)) ↦ (i + m, j, k, l + m)`. -/
def pbwCombine (m : Nat) (p : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  (p.1 + m, p.2.1, p.2.2.1, p.2.2.2 + m)

/-- Inverse of `pbwCombine`: extract `m = min(i, l)` and normal form `(i - m, j, k, l - m)`. -/
def pbwSplit (q : Nat × Nat × Nat × Nat) : Nat × (Nat × Nat × Nat × Nat) :=
  let m := min q.1 q.2.2.2
  (m, (q.1 - m, q.2.1, q.2.2.1, q.2.2.2 - m))

/-- Degree-`2` comultiplication `Δ : O_q(M_2)_2 → O_q(M_2)_2 ⊗ O_q(M_2)_2` in the PBW basis
`0:a², 1:ab, 2:ac, 3:ad, 4:b², 5:bc, 6:bd, 7:c², 8:cd, 9:d²`. -/
def delta2 {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone : R)
    (q qInv : R) (v : Fin 10 → R) (i j : Fin 10) : R :=
  let c2 := radd rone (rmul qInv qInv)
  match i.val, j.val with
  | 0, 0 => v ⟨0, by decide⟩
  | 0, 1 => v ⟨1, by decide⟩
  | 0, 4 => v ⟨4, by decide⟩
  | 1, 2 => rmul c2 (v ⟨0, by decide⟩)
  | 1, 3 => v ⟨1, by decide⟩
  | 1, 5 => rmul qInv (v ⟨1, by decide⟩)
  | 1, 6 => rmul c2 (v ⟨4, by decide⟩)
  | 2, 0 => v ⟨2, by decide⟩
  | 2, 1 => radd (v ⟨3, by decide⟩) (rmul qInv (v ⟨5, by decide⟩))
  | 2, 4 => v ⟨6, by decide⟩
  | 3, 2 => v ⟨2, by decide⟩
  | 3, 3 => v ⟨3, by decide⟩
  | 3, 5 => v ⟨5, by decide⟩
  | 3, 6 => v ⟨6, by decide⟩
  | 4, 7 => v ⟨0, by decide⟩
  | 4, 8 => v ⟨1, by decide⟩
  | 4, 9 => v ⟨4, by decide⟩
  | 5, 2 => rmul qInv (v ⟨2, by decide⟩)
  | 5, 3 => v ⟨5, by decide⟩
  | 5, 5 => radd (v ⟨3, by decide⟩) (rmul (rsub radd rneg qInv q) (v ⟨5, by decide⟩))
  | 5, 6 => rmul qInv (v ⟨6, by decide⟩)
  | 6, 7 => v ⟨2, by decide⟩
  | 6, 8 => radd (v ⟨3, by decide⟩) (rmul qInv (v ⟨5, by decide⟩))
  | 6, 9 => v ⟨6, by decide⟩
  | 7, 0 => v ⟨7, by decide⟩
  | 7, 1 => v ⟨8, by decide⟩
  | 7, 4 => v ⟨9, by decide⟩
  | 8, 2 => rmul c2 (v ⟨7, by decide⟩)
  | 8, 3 => v ⟨8, by decide⟩
  | 8, 5 => rmul qInv (v ⟨8, by decide⟩)
  | 8, 6 => rmul c2 (v ⟨9, by decide⟩)
  | 9, 7 => v ⟨7, by decide⟩
  | 9, 8 => v ⟨8, by decide⟩
  | 9, 9 => v ⟨9, by decide⟩
  | _, _ => rzero

/-- Counit `ε : O_q(M_2)_2 → R` (`ε(a²) = ε(ad) = ε(d²) = 1`, `0` on other basis monomials). -/
def eps2 {R : Type} (radd : R → R → R) (v : Fin 10 → R) : R :=
  radd (radd (v ⟨0, by decide⟩) (v ⟨3, by decide⟩)) (v ⟨9, by decide⟩)

/-- Quantum determinant `det_q = ad - q bc` in `O_q(M_2)_2`. -/
def det2Vec {R : Type} (rneg : R → R) (rzero rone q : R) : Fin 10 → R
  | ⟨3, _⟩ => rone
  | ⟨5, _⟩ => rneg q
  | _ => rzero

/-- Basis vector `e_idx` in `Fin 10 → R`. -/
def basis10 {R : Type} (rzero rone : R) (idx : Fin 10) (i : Fin 10) : R :=
  if i = idx then rone else rzero

/-- Linear functional `F(v) = v_ad - q · v_bc` cutting out the `9`-dimensional simple
subcoalgebra `C_2 = ker F ⊂ O_q(M_2)_2`. -/
def harmonicFunctional {R : Type} (radd rmul : R → R → R) (rneg : R → R) (q : R)
    (v : Fin 10 → R) : R :=
  rsub radd rneg (v ⟨3, by decide⟩) (rmul q (v ⟨5, by decide⟩))

/-- Sum of `(n - 2k + 1)²` for `0 ≤ 2k ≤ n` (`dim C_{n - 2k}`). -/
def peterWeylDimSum : Nat → Nat
  | 0 => 1
  | 1 => 4
  | n + 2 => (n + 3) * (n + 3) + peterWeylDimSum n

/-- Main theorem for MO-50867:
(1) For `q ≠ 1`, every Manin quadruple `(A, B, C, D)` with `AD - qBC = 1` in a connected
    `ℕ`-graded domain over an integral domain `R` is purely degree-`0` scalar (no injective
    or non-scalar unital algebra embedding `O_q(SL_2) → O_q(M_2)`);
(2) At `q = 1`, non-scalar unital algebra maps `O_1(SL_2) → O_1(M_2)` do exist;
(3) Canonical PBW linear splitting `ℕ × B_SL ≃ ℕ⁴` of `O_q(M_2)`, while `V_PBW` fails to
    be a subcoalgebra (explicit `(ad, bc)`-leak `1` in `Δ(bc)`);
(4) Canonical coalgebra / Peter–Weyl embedding on `O_q(M_2)_2`: `det_q` is group-like,
    `C_2 = ker F` is a `9`-dimensional subcoalgebra, `O_q(M_2)_2 = C_2 ⊕ R · det_q` and
    `σ_coalg(bc) = (1 + q²)⁻¹(q·ad + bc - q·1)` whenever `1 + q²` is invertible, no
    complementary subcoalgebra exists when `1 + q² = 0`, and `6 · peterWeylDimSum n = (n+3)(n+2)(n+1)`. -/
theorem main :
    -- Part 1: Algebraic obstruction for q ≠ 1
    (∀ {R V : Type}
        (radd rmul : R → R → R) (rneg : R → R) (rzero rone q : R)
        (vzero : V) (vadd : V → V → V) (vneg : V → V) (smul : R → V → V)
        (gmul : (Nat → V) → (Nat → V) → (Nat → V))
        (gone : Nat → V) (c0 : (Nat → V) → R),
      IsIntegralDomain R radd rmul rneg rzero rone →
      (∀ x y : R, x = y ∨ x ≠ y) →
      (∀ u v : V, u = v ∨ u ≠ v) →
      q ≠ rone →
      IsConnectedGradedDomain radd rmul rneg rzero rone vzero vadd vneg smul gmul gone c0 →
      ∀ (A B C D : Nat → V),
        HasFiniteSupport vzero A → HasFiniteSupport vzero B →
        HasFiniteSupport vzero C → HasFiniteSupport vzero D →
        (∀ m, gmul A B m = smul q (gmul B A m)) →
        (∀ m, gmul A C m = smul q (gmul C A m)) →
        (∀ m, gmul B D m = smul q (gmul D B m)) →
        (∀ m, gmul C D m = smul q (gmul D C m)) →
        (∀ m, vadd (gmul A D m) (vneg (smul q (gmul B C m))) = gone m) →
        (∀ m, 1 ≤ m → A m = vzero ∧ B m = vzero ∧ C m = vzero ∧ D m = vzero) ∧
        (((∀ m, B m = vzero) ∧ (∀ m, C m = vzero) ∧ rmul (c0 A) (c0 D) = rone) ∨
         ((∀ m, A m = vzero) ∧ (∀ m, D m = vzero) ∧ rneg (rmul q (rmul (c0 B) (c0 C))) = rone))) ∧
    -- Part 2: Sharpness at q = 1 (non-scalar unital algebra map into ℤ[b])
    ((∀ m, polyMul polyOne polyB m = 1 * polyMul polyB polyOne m) ∧
     (∀ m, polyMul polyOne polyZero m = 1 * polyMul polyZero polyOne m) ∧
     (∀ m, polyMul polyB polyOne m = 1 * polyMul polyOne polyB m) ∧
     (∀ m, polyMul polyZero polyOne m = 1 * polyMul polyOne polyZero m) ∧
     (∀ m, polyMul polyOne polyOne m - 1 * polyMul polyB polyZero m = polyOne m) ∧
     polyB 1 ≠ 0) ∧
    -- Part 3: Canonical PBW linear splitting and non-subcoalgebra failure
    ((∀ m p, (p.1 = 0 ∨ p.2.2.2 = 0) → pbwSplit (pbwCombine m p) = (m, p)) ∧
     (∀ q, pbwCombine (pbwSplit q).1 (pbwSplit q).2 = q ∧
           ((pbwSplit q).2.1 = 0 ∨ (pbwSplit q).2.2.2.2 = 0)) ∧
     (∀ {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone q qInv : R),
       rone ≠ rzero →
       delta2 radd rmul rneg rzero rone q qInv (basis10 rzero rone ⟨5, by decide⟩)
         ⟨3, by decide⟩ ⟨5, by decide⟩ ≠ rzero)) ∧
    -- Part 4: Canonical coalgebra / Peter-Weyl decomposition & exact 1 + q² ≠ 0 threshold
    ((∀ {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone q qInv : R),
        IsCommRing R radd rmul rneg rzero rone →
        rmul q qInv = rone →
        -- 4a: det_q is group-like
        ((∀ i j : Fin 10,
            delta2 radd rmul rneg rzero rone q qInv (det2Vec rneg rzero rone q) i j =
              rmul (det2Vec rneg rzero rone q i) (det2Vec rneg rzero rone q j)) ∧
         eps2 radd (det2Vec rneg rzero rone q) = rone) ∧
        -- 4b: C_2 = ker F is a subcoalgebra
        (∀ v : Fin 10 → R, harmonicFunctional radd rmul rneg q v = rzero →
          (∀ j : Fin 10,
            harmonicFunctional radd rmul rneg q
              (fun i => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero) ∧
          (∀ i : Fin 10,
            harmonicFunctional radd rmul rneg q
              (fun j => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero)) ∧
        -- 4c: When 1 + q² is invertible, O_q(M_2)_2 = C_2 ⊕ R·det_q and σ_coalg(bc) splits π
        (∀ inv1q2 : R, rmul inv1q2 (radd rone (rmul q q)) = rone →
          (∀ v : Fin 10 → R,
            let lam := rmul inv1q2 (harmonicFunctional radd rmul rneg q v)
            let w : Fin 10 → R := fun i => rsub radd rneg (v i) (rmul lam (det2Vec rneg rzero rone q i))
            harmonicFunctional radd rmul rneg q w = rzero ∧
            (∀ i : Fin 10, radd (w i) (rmul lam (det2Vec rneg rzero rone q i)) = v i)) ∧
          (let s_ad := rmul inv1q2 q
           let s_bc := inv1q2
           let s_1 := rneg (rmul inv1q2 q)
           let s_vec : Fin 10 → R := fun i =>
             if i = ⟨3, by decide⟩ then s_ad else if i = ⟨5, by decide⟩ then s_bc else rzero
           harmonicFunctional radd rmul rneg q s_vec = rzero ∧
           radd s_1 (eps2 radd s_vec) = rzero ∧
           radd s_1 s_ad = rzero ∧
           radd (rmul q s_ad) s_bc = rone)) ∧
        -- 4d: When 1 + q² = 0 and 1 ≠ 0, no subcoalgebra complements R · det_q
        (radd rone (rmul q q) = rzero → rone ≠ rzero →
          ¬ ∃ ψ : (Fin 10 → R) → R,
              (∀ u v, ψ (fun i => radd (u i) (v i)) = radd (ψ u) (ψ v)) ∧
              (∀ c u, ψ (fun i => rmul c (u i)) = rmul c (ψ u)) ∧
              ψ (det2Vec rneg rzero rone q) = rone ∧
              (∀ v, ψ v = rzero →
                ∀ i : Fin 10, ψ (fun j => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero))) ∧
     -- 4e: All-degree Peter-Weyl dimension identity
     (∀ n : Nat, 6 * peterWeylDimSum n = (n + 3) * (n + 2) * (n + 1))) := by
  sorry

end OMA.S_mo_50867
