import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

namespace OMA.S_mo_185399

section Definitions

variable {R : Type*} [CommRing R] {r : ℕ}

/-- Elementary root vector `e_{a,b} = E_{a,b}` in `gl_{r+1}(R)` (for `a ≠ b`, a root vector of `sl_{r+1}`). -/
def rootVec (a b : Fin (r + 1)) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.single a b 1

/-- Simple coroot `h_i = E_{i,i} - E_{i+1,i+1} = [e_{i,i+1}, e_{i+1,i}]` for `i : Fin r`. -/
def simpleCoroot (i : Fin r) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  rootVec i.castSucc i.castSucc - rootVec i.succ i.succ

/-- Dual simple-coroot coordinate `h_i*(X) = ∑_{j ≤ i} X_{j,j}` on `sl_{r+1}(R)`. -/
def corootDual (i : Fin r) (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : R :=
  ∑ j : Fin (r + 1), if j.val ≤ i.val then X j j else 0

/-- Dual root coordinate `e_{a,b}*(X) = X_{a,b}`. -/
def rootDual (a b : Fin (r + 1)) (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : R :=
  X a b

/-- Diagonal weight `d_j(h) = h_j - h_{j-1}` (with boundary convention `h_{-1} = h_r = 0`)
recovering the `j`-th diagonal entry of a traceless matrix from its simple-coroot coordinates `h`. -/
def diagWeight (h : Fin r → R) (j : Fin (r + 1)) : R :=
  (if hj : j.val < r then h ⟨j.val, hj⟩ else 0) -
  (if hj0 : 0 < j.val then h ⟨j.val - 1, by omega⟩ else 0)

/-- Reconstruction of a matrix in `sl_{r+1}(R)` from its dual root-space coordinates `(h*, e*)`. -/
def coordMatrix (h : Fin r → R) (e : Fin (r + 1) → Fin (r + 1) → R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun a b => if a = b then diagWeight h a else e a b

/-- Type `A_r` Cartan matrix entry `A_{i,j}` (`2` on diagonal, `-1` on super/sub-diagonal, `0` else). -/
def cartanEntry (i j : Fin r) : R :=
  if i = j then 2
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
  else 0

/-- Explicit closed-walk invariant polynomial of degree `k + 1` in the dual root-space coordinates
`(h*, e*)`, summing edge weights over all closed walks of length `k + 1` in the root graph. -/
def closedWalkPoly (k : ℕ) (h : Fin r → R) (e : Fin (r + 1) → Fin (r + 1) → R) : R :=
  ∑ w : Fin (k + 1) → Fin (r + 1),
    ∏ t : Fin (k + 1),
      coordMatrix h e (w t) (w ⟨(t.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)

/-- Permutation matrix `P_σ` realizing the Weyl group `W = S_{r+1}` in `GL_{r+1}(R)`. -/
def permMatrix (σ : Equiv.Perm (Fin (r + 1))) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun a b => if σ b = a then 1 else 0

/-- The `k`-th elementary symmetric polynomial `e_k(d_0, ..., d_r)` in the diagonal weights. -/
def elemSym (k : ℕ) (d : Fin (r + 1) → R) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin (r + 1))).powersetCard k, ∏ j ∈ s, d j

/-- The `k`-th power-sum symmetric polynomial `p_k(d_0, ..., d_r) = ∑_j d_j^k`. -/
def powerSum (k : ℕ) (d : Fin (r + 1) → R) : R :=
  ∑ j : Fin (r + 1), d j ^ k

end Definitions

/-- Explicit invariant polynomial generators on `sl_{r+1}(R)` in the dual root-space basis
(`mo-185399`).

For the Type `A_r` semisimple Lie algebra `g = sl_{r+1}(R)` with root-space Chevalley basis
`{h_i = [e_{i,i+1}, e_{i+1,i}]}_{i ∈ Fin r} ∪ {e_{a,b}}_{a ≠ b}` and dual basis
`{h_i*} ∪ {e_{a,b}*}`:

1. **Chevalley Basis & Dual Basis**: Each simple coroot satisfies `h_i = [e_{i,i+1}, e_{i+1,i}]`,
   `{h_i*} ∪ {e_{a,b}*}` is biorthogonal to `{h_i} ∪ {e_{a,b}}`, and every traceless matrix `X`
   expands uniquely in the root-space basis as `coordMatrix (corootDual · X) (rootDual · · X)`.
2. **Closed-Walk Polynomial Formula & Adjoint Invariance**: For every `k : ℕ`, the degree-`(k+1)`
   power-trace invariant `Tr(X^{k+1})` equals the explicit closed-walk polynomial
   `closedWalkPoly k (h*(X)) (e*(X))` in the dual root-space indeterminates, is invariant under
   `Ad(GL_{r+1}(R))` conjugation `X ↦ g X g⁻¹`, and satisfies infinitesimal `ad`-invariance
   `Tr(∑_j X^j [Y, X] X^{k-j}) = 0`.
3. **Explicit Degree-2 (Cartan-Killing) & Degree-3 (Root-Triangle) Formulas**:
   - `Tr(X²) = ∑_{i,j} A_{ij} h_i*(X) h_j*(X) + ∑_{a ≠ b} e_{ab}*(X) e_{ba}*(X)` where `A` is
     the Type `A_r` Cartan matrix;
   - `Tr(X³) = ∑_j d_j(h*(X))³ + 3 ∑_{a ≠ b} d_a(h*(X)) e_{ab}*(X) e_{ba}*(X)
     + ∑_{a≠b, b≠c, c≠a} e_{ab}*(X) e_{bc}*(X) e_{ca}*(X)`.
4. **Chevalley Restriction, Weyl Invariance & Newton's Identities**: On the Cartan subalgebra
   `t` (`e_{ab}*(X) = 0` for `a ≠ b`), `Tr(X^{k+1})` restricts to `powerSum (k + 1) (diagWeight (h*(X)))`;
   both `Tr(X^k)` and the restricted symmetric polynomials `powerSum k`, `elemSym k` are invariant
   under the Weyl group `W = S_{r+1}`; and Newton's identities
   `k · e_k(d) = ∑_{m < k} (-1)^m e_{k-1-m}(d) p_{m+1}(d)` relate the power-sum restrictions to the
   elementary symmetric generators of the Weyl-invariant ring. -/
theorem main :
    ∀ (R : Type*) [CommRing R] (r : ℕ),
      -- 1. Chevalley basis bracket, biorthogonality, and unique root-space expansion
      ((∀ i : Fin r,
          simpleCoroot (R := R) i =
            rootVec i.castSucc i.succ * rootVec i.succ i.castSucc -
            rootVec i.succ i.castSucc * rootVec i.castSucc i.succ) ∧
       (∀ i j : Fin r,
          corootDual i (simpleCoroot (R := R) j) = if i = j then 1 else 0) ∧
       (∀ (i : Fin r) (a b : Fin (r + 1)), a ≠ b →
          corootDual i (rootVec (R := R) a b) = 0) ∧
       (∀ (a b : Fin (r + 1)) (j : Fin r), a ≠ b →
          rootDual a b (simpleCoroot (R := R) j) = 0) ∧
       (∀ (a b c d : Fin (r + 1)),
          rootDual a b (rootVec (R := R) c d) = if a = c ∧ b = d then 1 else 0) ∧
       (∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Matrix.trace X = 0 →
          X = (∑ i : Fin r, corootDual i X • simpleCoroot i) +
              ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
                if a ≠ b then rootDual a b X • rootVec a b else 0) ∧
       (∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Matrix.trace X = 0 →
          X = coordMatrix (fun i => corootDual i X) (fun a b => rootDual a b X))) ∧
      -- 2. Closed-walk polynomial expansion and Ad / ad invariance
      ((∀ (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R), Matrix.trace X = 0 →
          ∀ k : ℕ, Matrix.trace (X ^ (k + 1)) =
            closedWalkPoly k (fun i => corootDual i X) (fun a b => rootDual a b X)) ∧
       (∀ (g : (Matrix (Fin (r + 1)) (Fin (r + 1)) R)ˣ)
          (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (k : ℕ),
          Matrix.trace ((g.val * X * g.inv) ^ k) = Matrix.trace (X ^ k)) ∧
       (∀ (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (k : ℕ),
          Matrix.trace (∑ j : Fin (k + 1),
            X ^ j.val * (Y * X - X * Y) * X ^ (k - j.val)) = 0)) ∧
      -- 3. Explicit degree-2 Cartan-Killing and degree-3 root-triangle formulas
      ((∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Matrix.trace X = 0 →
          Matrix.trace (X ^ 2) =
            (∑ i : Fin r, ∑ j : Fin r,
              cartanEntry (R := R) i j * corootDual i X * corootDual j X) +
            ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
              if a ≠ b then rootDual a b X * rootDual b a X else 0) ∧
       (∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) R, Matrix.trace X = 0 →
          Matrix.trace (X ^ 3) =
            (∑ j : Fin (r + 1), diagWeight (fun i => corootDual i X) j ^ 3) +
            3 * (∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
              if a ≠ b then
                diagWeight (fun i => corootDual i X) a * rootDual a b X * rootDual b a X
              else 0) +
            ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
              if a ≠ b ∧ b ≠ c ∧ c ≠ a then
                rootDual a b X * rootDual b c X * rootDual c a X
              else 0)) ∧
      -- 4. Chevalley restriction to t, Weyl-group S_{r+1} invariance, and Newton's identities
      ((∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) R,
          Matrix.trace X = 0 →
          (∀ a b : Fin (r + 1), a ≠ b → rootDual a b X = 0) →
          ∀ k : ℕ, Matrix.trace (X ^ (k + 1)) =
            powerSum (k + 1) (diagWeight (fun i => corootDual i X))) ∧
       (∀ σ : Equiv.Perm (Fin (r + 1)),
          permMatrix (R := R) σ * permMatrix σ⁻¹ = 1 ∧
          (∀ (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (k : ℕ),
            Matrix.trace ((permMatrix σ * X * permMatrix σ⁻¹) ^ k) = Matrix.trace (X ^ k)) ∧
          (∀ (d : Fin (r + 1) → R) (k : ℕ),
            powerSum k (d ∘ σ) = powerSum k d ∧ elemSym k (d ∘ σ) = elemSym k d)) ∧
       (∀ (d : Fin (r + 1) → R) (k : ℕ),
          (k : R) * elemSym k d =
            ∑ m : Fin k, (-1 : R) ^ m.val *
              elemSym (k - 1 - m.val) d * powerSum (m.val + 1) d)) := by
  sorry

end OMA.S_mo_185399
