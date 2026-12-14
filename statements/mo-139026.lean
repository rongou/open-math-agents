import Mathlib.Tactic.Ring

/-!
# When Does Bogomolov's Inequality Become an Equality? (mo-139026)

We formalize Lübke's Chern–Weil theorem characterizing equality in Bogomolov's inequality
$2 r c_2(V) - (r - 1) c_1(V)^2 \ge 0$ (in particular $4 c_2(V) - c_1(V)^2 \ge 0$ for rank $r = 2$)
for Hermitian–Einstein (stable) vector bundles on a complex surface:

1. **General Rank-$r$ Chern–Weil Discriminant Identity**: On actual $r \times r$ matrices
   over $\mathbb{Q}(i)$ representing the $(1,1)$-curvature components $(A, D, B, B^*)$ of a
   unitary connection on a rank-$r$ Hermitian bundle over a Kähler surface, the Bogomolov
   discriminant $(2,2)$-form coefficient equals
   $2 r (\operatorname{tr}(B^\circ (B^\circ)^*) - \operatorname{tr}(A^\circ D^\circ))$,
   where $X^\circ = X - \frac{\operatorname{tr}(X)}{r} I_r$ is the trace-free (projective)
   curvature.
2. **Bogomolov–Lübke Inequality and Exact Projective Flatness Criterion**: Under the
   Hermitian–Einstein condition $A + D = \lambda I_r$ (with $A, D$ Hermitian), the Bogomolov
   discriminant is real and equals $2 r (\|A^\circ\|_F^2 + \|B^\circ\|_F^2) \ge 0$, and
   **equality holds if and only if** $A^\circ = 0$, $D^\circ = 0$, and $B^\circ = 0$ — i.e.,
   the curvature is purely scalar (projectively flat).
3. **Line-Bundle Twist Invariance & Concrete Rank-2 Witnesses**: Twisting by any scalar
   curvature $(\alpha I_r, \delta I_r, \beta I_r)$ preserves both the trace-free curvature
   and the Bogomolov discriminant; for rank $r = 2$, an explicit unstable split bundle
   $A = D = \operatorname{diag}(1, -1)$, $B = 0$ violates Bogomolov's inequality
   ($4 c_2 - c_1^2 = -8 < 0$), while the non-flat projectively flat bundle $A = D = I_2$,
   $B = 0$ has $c_1^2 = 8 \neq 0$, $c_2 = 2 \neq 0$, and achieves exact equality
   $4 c_2 - c_1^2 = 0$.
-/

namespace OMA.S_mo_139026

/-- Addition in $\mathbb{Q}(i) \cong \mathbb{Q} \times \mathbb{Q}$. -/
def cAdd (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 + w.1, z.2 + w.2)

/-- Subtraction in $\mathbb{Q}(i)$. -/
def cSub (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 - w.1, z.2 - w.2)

/-- Multiplication in $\mathbb{Q}(i)$. -/
def cMul (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Complex conjugation in $\mathbb{Q}(i)$. -/
def cConj (z : ℚ × ℚ) : ℚ × ℚ := (z.1, -z.2)

/-- Squared modulus $|z|^2 \in \mathbb{Q}$ in $\mathbb{Q}(i)$. -/
def cNormSq (z : ℚ × ℚ) : ℚ := z.1 * z.1 + z.2 * z.2

/-- Finite sum of a sequence of rational numbers. -/
def finSumQ : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => finSumQ n (fun i => f i.castSucc) + f (Fin.last n)

/-- Finite sum of a sequence of elements in $\mathbb{Q}(i)$. -/
def finSumC : (n : ℕ) → (Fin n → ℚ × ℚ) → ℚ × ℚ
  | 0, _ => (0, 0)
  | n + 1, f => cAdd (finSumC n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Matrix multiplication on $M_r(\mathbb{Q}(i))$. -/
def matMul (r : ℕ) (A B : Fin r → Fin r → ℚ × ℚ) : Fin r → Fin r → ℚ × ℚ :=
  fun i j => finSumC r (fun k => cMul (A i k) (B k j))

/-- Conjugate transpose (Hermitian adjoint) on $M_r(\mathbb{Q}(i))$. -/
def matAdj (r : ℕ) (A : Fin r → Fin r → ℚ × ℚ) : Fin r → Fin r → ℚ × ℚ :=
  fun i j => cConj (A j i)

/-- Matrix trace on $M_r(\mathbb{Q}(i))$. -/
def matTr (r : ℕ) (A : Fin r → Fin r → ℚ × ℚ) : ℚ × ℚ :=
  finSumC r (fun i => A i i)

/-- Identity matrix $I_r \in M_r(\mathbb{Q}(i))$. -/
def matId (r : ℕ) : Fin r → Fin r → ℚ × ℚ :=
  fun i j => if i = j then (1, 0) else (0, 0)

/-- Matrix addition on $M_r(\mathbb{Q}(i))$. -/
def matAdd (r : ℕ) (A B : Fin r → Fin r → ℚ × ℚ) : Fin r → Fin r → ℚ × ℚ :=
  fun i j => cAdd (A i j) (B i j)

/-- Matrix subtraction on $M_r(\mathbb{Q}(i))$. -/
def matSub (r : ℕ) (A B : Fin r → Fin r → ℚ × ℚ) : Fin r → Fin r → ℚ × ℚ :=
  fun i j => cSub (A i j) (B i j)

/-- Scalar multiplication on $M_r(\mathbb{Q}(i))$. -/
def matScale (r : ℕ) (c : ℚ × ℚ) (A : Fin r → Fin r → ℚ × ℚ) : Fin r → Fin r → ℚ × ℚ :=
  fun i j => cMul c (A i j)

/-- Trace-free (projective) part $X^\circ = X - \frac{\operatorname{tr}(X)}{r} I_r$. -/
def matTraceFree (r : ℕ) (A : Fin r → Fin r → ℚ × ℚ) : Fin r → Fin r → ℚ × ℚ :=
  let t := matTr r A
  matSub r A (matScale r (t.1 / (r : ℚ), t.2 / (r : ℚ)) (matId r))

/-- Squared Frobenius norm $\|A\|_F^2 = \sum_{i,j} |A_{ij}|^2 \in \mathbb{Q}$. -/
def matFrobSq (r : ℕ) (A : Fin r → Fin r → ℚ × ℚ) : ℚ :=
  finSumQ r (fun i => finSumQ r (fun j => cNormSq (A i j)))

/-- Chern–Weil $(2,2)$-form coefficient of $c_1(\Omega)^2$ for curvature $(A, D, B, B^*)$. -/
def chern1Sq (r : ℕ) (A D B : Fin r → Fin r → ℚ × ℚ) : ℚ × ℚ :=
  cMul (2, 0) (cSub (cMul (matTr r A) (matTr r D))
                    (cMul (matTr r B) (matTr r (matAdj r B))))

/-- Chern–Weil $(2,2)$-form coefficient of $c_2(\Omega) = \frac{1}{2}(c_1^2 - \operatorname{tr}(\Omega^2))$. -/
def chern2 (r : ℕ) (A D B : Fin r → Fin r → ℚ × ℚ) : ℚ × ℚ :=
  cSub (cSub (cMul (matTr r A) (matTr r D)) (matTr r (matMul r A D)))
       (cSub (cMul (matTr r B) (matTr r (matAdj r B))) (matTr r (matMul r B (matAdj r B))))

/-- Bogomolov discriminant $2 r c_2(\Omega) - (r - 1) c_1(\Omega)^2$. -/
def bogomolovDisc (r : ℕ) (A D B : Fin r → Fin r → ℚ × ℚ) : ℚ × ℚ :=
  cSub (cMul (2 * (r : ℚ), 0) (chern2 r A D B))
       (cMul (((r : ℚ) - 1), 0) (chern1Sq r A D B))

/-- Split unstable rank-2 curvature matrix $\operatorname{diag}(1, -1)$. -/
def unstableDiag2 : Fin 2 → Fin 2 → ℚ × ℚ
  | 0, 0 => (1, 0)
  | 1, 1 => (-1, 0)
  | _, _ => (0, 0)

theorem main :
    -- Part 1: General rank-r Chern–Weil discriminant identity (r ≥ 1)
    (∀ (r : ℕ), r ≥ 1 →
      ∀ (A D B : Fin r → Fin r → ℚ × ℚ),
        matTr r (matTraceFree r A) = (0, 0) ∧
        bogomolovDisc r A D B =
          cMul (2 * (r : ℚ), 0)
            (cSub (matTr r (matMul r (matTraceFree r B) (matAdj r (matTraceFree r B))))
                  (matTr r (matMul r (matTraceFree r A) (matTraceFree r D))))) ∧
    -- Part 2: Bogomolov–Lübke inequality and exact projective-flatness equality criterion
    (∀ (r : ℕ), r ≥ 1 →
      ∀ (A D B : Fin r → Fin r → ℚ × ℚ) (lam : ℚ),
        matAdj r A = A →
        matAdj r D = D →
        matAdd r A D = matScale r (lam, 0) (matId r) →
        bogomolovDisc r A D B =
          (2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)), 0) ∧
        (0 : ℚ) ≤ (bogomolovDisc r A D B).1 ∧
        ((bogomolovDisc r A D B).1 = 0 ↔
          (∀ i j, matTraceFree r A i j = (0, 0)) ∧
          (∀ i j, matTraceFree r D i j = (0, 0)) ∧
          (∀ i j, matTraceFree r B i j = (0, 0)))) ∧
    -- Part 3: Line-bundle twist invariance of trace-free curvature and Bogomolov discriminant
    (∀ (r : ℕ), r ≥ 1 →
      ∀ (A D B : Fin r → Fin r → ℚ × ℚ) (alpha delta beta : ℚ × ℚ),
        let A' := matAdd r A (matScale r alpha (matId r))
        let D' := matAdd r D (matScale r delta (matId r))
        let B' := matAdd r B (matScale r beta (matId r))
        (∀ i j, matTraceFree r A' i j = matTraceFree r A i j) ∧
        bogomolovDisc r A' D' B' = bogomolovDisc r A D B) ∧
    -- Part 4: Concrete rank-2 witnesses (unstable violation vs. non-flat projectively flat equality)
    (let Z2 : Fin 2 → Fin 2 → ℚ × ℚ := fun _ _ => (0, 0)
     matAdj 2 unstableDiag2 = unstableDiag2 ∧
     chern1Sq 2 unstableDiag2 unstableDiag2 Z2 = (0, 0) ∧
     (bogomolovDisc 2 unstableDiag2 unstableDiag2 Z2).1 = -8 ∧
     matAdj 2 (matId 2) = matId 2 ∧
     matAdd 2 (matId 2) (matId 2) = matScale 2 (2, 0) (matId 2) ∧
     chern1Sq 2 (matId 2) (matId 2) Z2 = (8, 0) ∧
     chern2 2 (matId 2) (matId 2) Z2 = (2, 0) ∧
     bogomolovDisc 2 (matId 2) (matId 2) Z2 = (0, 0)) := by
  sorry

end OMA.S_mo_139026
