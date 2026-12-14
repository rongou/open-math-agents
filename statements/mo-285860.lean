import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Relationship Between the Casimir Element and the Yangian R-Matrix (MO 285860)

Formalization of the exact algebraic relationship between the split/quadratic Casimir
element of `sl(n, k)` and the rational Yangian `R`-matrix of `Y(sl_n)` on `V ⊗ V`
(`V = k^n`):
1. **Split & Quadratic Casimir of `sl(n, k)`**:
   - The `gl(n)` split Casimir `Ω_gl = ∑_{a,b} E_{ab} ⊗ E_{ba}` equals the tensor swap
     operator `P`, and the `sl(n)` split Casimir `Ω_sl = Ω_gl - n⁻¹ I` equals `P - n⁻¹ I`.
   - The quadratic Casimir `C_sl = ∑_{a,b} E_{ab} E_{ba} - n⁻¹ I_n` acts on the fundamental
     representation `V = k^n` as the scalar `(n² - 1) / n · I_n`.
   - For `sl(2, k)` in the Chevalley basis `(e, f, h)`, the explicit Casimir tensors
     `e ⊗ f + f ⊗ e + 2⁻¹ (h ⊗ h)` and `e f + f e + 2⁻¹ h²` equal `P - 2⁻¹ I` and
     `(3 / 2) I_2`, respectively.
2. **Yangian Rational `R`-Matrix & Quantum Yang--Baxter Equation (QYBE)**:
   - Defining `R(u) = I + u⁻¹ (Ω_sl + n⁻¹ I) = I + u⁻¹ P` (and polynomial form
     `R̃(u) = (u + n⁻¹) I + Ω_sl = u I + P`), `R(u)` satisfies the quantum Yang--Baxter
     equation `R₁₂(u - v) R₁₃(u) R₂₃(v) = R₂₃(v) R₁₃(u) R₁₂(u - v)`, unitarity
     `R(u) R(-u) = (1 - u⁻²) I`, and `gl(n)`/`sl(n)`-invariance `[R(u), Δ(X)] = 0`.
3. **Semiclassical Limit & Classical Yang--Baxter Equation (CYBE)**:
   - The split Casimir `Ω_sl` satisfies `gl(n)`/`sl(n)`-invariance `[Ω_sl, Δ(X)] = 0` and
     the Drinfeld infinitesimal braid relations `[Ω₁₂, Ω₁₃ + Ω₂₃] = 0` and
     `[Ω₁₂ + Ω₁₃, Ω₂₃] = 0`.
   - The classical rational `r`-matrix `r(u) = u⁻¹ Ω_sl` (leading `u⁻¹` term of `R(u)`)
     satisfies the classical Yang--Baxter equation
     `[r₁₂(u - v), r₁₃(u)] + [r₁₂(u - v), r₂₃(v)] + [r₁₃(u), r₂₃(v)] = 0`.
-/

namespace OMA.S_mo_285860

/-- `n × n` matrix over `k`. -/
abbrev Mat (n : ℕ) (k : Type) : Type := Fin n → Fin n → k

/-- Matrix multiplication on `Mat n k`. -/
def matMul {n : ℕ} {k : Type} [Field k] (A B : Mat n k) : Mat n k :=
  fun i j => ∑ l : Fin n, A i l * B l j

/-- Identity matrix `I_n`. -/
def matId (n : ℕ) (k : Type) [Field k] : Mat n k :=
  fun i j => if i = j then 1 else 0

/-- Elementary matrix unit `E_{ab}`. -/
def matUnit {n : ℕ} (k : Type) [Field k] (a b : Fin n) : Mat n k :=
  fun i j => if i = a ∧ j = b then 1 else 0

/-- Linear operator on `V ⊗ V` where `V = k^n`. -/
abbrev Op2 (n : ℕ) (k : Type) : Type := (Fin n × Fin n → k) → (Fin n × Fin n → k)

/-- Linear operator on `V ⊗ V ⊗ V` where `V = k^n`. -/
abbrev Op3 (n : ℕ) (k : Type) : Type :=
  (Fin n × Fin n × Fin n → k) → (Fin n × Fin n × Fin n → k)

/-- Action of `A ⊗ B` on `V ⊗ V`. -/
def tensorAct {n : ℕ} {k : Type} [Field k] (A B : Mat n k) : Op2 n k :=
  fun T p => ∑ a : Fin n, ∑ b : Fin n, A p.1 a * B p.2 b * T (a, b)

/-- Identity operator on `V ⊗ V`. -/
def idOp2 (n : ℕ) (k : Type) : Op2 n k := fun T => T

/-- Tensor swap (permutation) operator `P(v ⊗ w) = w ⊗ v` on `V ⊗ V`. -/
def swapOp2 (n : ℕ) (k : Type) : Op2 n k := fun T p => T (p.2, p.1)

/-- Pointwise linear combination of operators on `V ⊗ V`. -/
def op2Add {n : ℕ} {k : Type} [Field k] (F G : Op2 n k) : Op2 n k :=
  fun T p => F T p + G T p

/-- Pointwise subtraction of operators on `V ⊗ V`. -/
def op2Sub {n : ℕ} {k : Type} [Field k] (F G : Op2 n k) : Op2 n k :=
  fun T p => F T p - G T p

/-- Scalar multiplication on `Op2 n k`. -/
def op2Smul {n : ℕ} {k : Type} [Field k] (c : k) (F : Op2 n k) : Op2 n k :=
  fun T p => c * F T p

/-- Commutator `[F, G] = F ∘ G - G ∘ F` on `Op2 n k`. -/
def op2Comm {n : ℕ} {k : Type} [Field k] (F G : Op2 n k) : Op2 n k :=
  fun T p => F (G T) p - G (F T) p

/-- Diagonal Lie algebra action `Δ(X) = X ⊗ I + I ⊗ X` on `V ⊗ V`. -/
def diagAct {n : ℕ} {k : Type} [Field k] (X : Mat n k) : Op2 n k :=
  op2Add (tensorAct X (matId n k)) (tensorAct (matId n k) X)

/-- The `gl(n)` split Casimir operator `Ω_gl = ∑_{a,b} E_{ab} ⊗ E_{ba}` on `V ⊗ V`. -/
def glSplitCasimir (n : ℕ) (k : Type) [Field k] : Op2 n k :=
  fun T p => ∑ a : Fin n, ∑ b : Fin n, tensorAct (matUnit k a b) (matUnit k b a) T p

/-- The `sl(n)` split Casimir operator `Ω_sl = Ω_gl - n⁻¹ I` on `V ⊗ V`. -/
def slSplitCasimir (n : ℕ) (k : Type) [Field k] : Op2 n k :=
  op2Sub (glSplitCasimir n k) (op2Smul ((n : k)⁻¹) (idOp2 n k))

/-- The quadratic Casimir element `C_sl = ∑_{a,b} E_{ab} E_{ba} - n⁻¹ I_n` on `V`. -/
def slQuadCasimir (n : ℕ) (k : Type) [Field k] : Mat n k :=
  fun i j =>
    (∑ a : Fin n, ∑ b : Fin n, matMul (matUnit k a b) (matUnit k b a) i j) -
    (n : k)⁻¹ * matId n k i j

/-- Chevalley generator `e = E_{01}` of `sl(2, k)`. -/
def sl2E (k : Type) [Field k] : Mat 2 k := matUnit k 0 1

/-- Chevalley generator `f = E_{10}` of `sl(2, k)`. -/
def sl2F (k : Type) [Field k] : Mat 2 k := matUnit k 1 0

/-- Chevalley generator `h = E_{00} - E_{11}` of `sl(2, k)`. -/
def sl2H (k : Type) [Field k] : Mat 2 k :=
  fun i j => matUnit k 0 0 i j - matUnit k 1 1 i j

/-- Explicit `sl(2)` split Casimir `e ⊗ f + f ⊗ e + 2⁻¹ (h ⊗ h)` in Chevalley basis. -/
def sl2ChevalleySplitCasimir (k : Type) [Field k] : Op2 2 k :=
  op2Add (op2Add (tensorAct (sl2E k) (sl2F k)) (tensorAct (sl2F k) (sl2E k)))
    (op2Smul ((2 : k)⁻¹) (tensorAct (sl2H k) (sl2H k)))

/-- Explicit `sl(2)` quadratic Casimir `e f + f e + 2⁻¹ h²` in Chevalley basis. -/
def sl2ChevalleyQuadCasimir (k : Type) [Field k] : Mat 2 k :=
  fun i j =>
    matMul (sl2E k) (sl2F k) i j + matMul (sl2F k) (sl2E k) i j +
    (2 : k)⁻¹ * matMul (sl2H k) (sl2H k) i j

/-- Yangian rational `R`-matrix `R(u) = I + u⁻¹ (Ω_sl + n⁻¹ I)` on `V ⊗ V`. -/
def yangR (n : ℕ) (k : Type) [Field k] (u : k) : Op2 n k :=
  op2Add (idOp2 n k)
    (op2Smul u⁻¹ (op2Add (slSplitCasimir n k) (op2Smul ((n : k)⁻¹) (idOp2 n k))))

/-- Polynomial Yangian `R`-matrix `R̃(u) = (u + n⁻¹) I + Ω_sl` on `V ⊗ V`. -/
def yangRPoly (n : ℕ) (k : Type) [Field k] (u : k) : Op2 n k :=
  op2Add (op2Smul (u + (n : k)⁻¹) (idOp2 n k)) (slSplitCasimir n k)

/-- Classical rational `r`-matrix `r(u) = u⁻¹ Ω_sl` on `V ⊗ V`. -/
def classicalR (n : ℕ) (k : Type) [Field k] (u : k) : Op2 n k :=
  op2Smul u⁻¹ (slSplitCasimir n k)

/-- Embedding `F ↦ F₁₂` from `Op2 n k` to `Op3 n k` (acting on slots `1, 2`). -/
def embed12 {n : ℕ} {k : Type} (F : Op2 n k) : Op3 n k :=
  fun T p => F (fun q => T (q.1, q.2, p.2.2)) (p.1, p.2.1)

/-- Embedding `F ↦ F₁₃` from `Op2 n k` to `Op3 n k` (acting on slots `1, 3`). -/
def embed13 {n : ℕ} {k : Type} (F : Op2 n k) : Op3 n k :=
  fun T p => F (fun q => T (q.1, p.2.1, q.2)) (p.1, p.2.2)

/-- Embedding `F ↦ F₂₃` from `Op2 n k` to `Op3 n k` (acting on slots `2, 3`). -/
def embed23 {n : ℕ} {k : Type} (F : Op2 n k) : Op3 n k :=
  fun T p => F (fun q => T (p.1, q.1, q.2)) (p.2.1, p.2.2)

/-- Pointwise addition of operators on `V ⊗ V ⊗ V`. -/
def op3Add {n : ℕ} {k : Type} [Field k] (F G : Op3 n k) : Op3 n k :=
  fun T p => F T p + G T p

/-- Commutator `[F, G] = F ∘ G - G ∘ F` on `Op3 n k`. -/
def op3Comm {n : ℕ} {k : Type} [Field k] (F G : Op3 n k) : Op3 n k :=
  fun T p => F (G T) p - G (F T) p

theorem main :
    (∀ (n : ℕ) (k : Type) [Field k],
      glSplitCasimir n k = swapOp2 n k ∧
      slSplitCasimir n k = op2Sub (swapOp2 n k) (op2Smul ((n : k)⁻¹) (idOp2 n k)) ∧
      ((n : k) ≠ 0 →
        ∀ i j : Fin n,
          slQuadCasimir n k i j = (((n : k) * (n : k) - 1) * (n : k)⁻¹) * matId n k i j) ∧
      (∀ (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n),
        op2Comm (slSplitCasimir n k) (diagAct X) T p = 0) ∧
      (∀ (u : k) (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n),
        op2Comm (yangR n k u) (diagAct X) T p = 0) ∧
      (∀ (u : k),
        yangR n k u = op2Add (idOp2 n k) (op2Smul u⁻¹ (swapOp2 n k)) ∧
        yangRPoly n k u = op2Add (op2Smul u (idOp2 n k)) (swapOp2 n k)) ∧
      (∀ (u v : k) (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n),
        embed12 (yangRPoly n k (u - v))
          (embed13 (yangRPoly n k u) (embed23 (yangRPoly n k v) T)) p =
        embed23 (yangRPoly n k v)
          (embed13 (yangRPoly n k u) (embed12 (yangRPoly n k (u - v)) T)) p) ∧
      (∀ (u v : k), u ≠ 0 → v ≠ 0 → u ≠ v →
        ∀ (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n),
        embed12 (yangR n k (u - v))
          (embed13 (yangR n k u) (embed23 (yangR n k v) T)) p =
        embed23 (yangR n k v)
          (embed13 (yangR n k u) (embed12 (yangR n k (u - v)) T)) p) ∧
      (∀ (u : k) (T : Fin n × Fin n → k) (p : Fin n × Fin n),
        yangR n k u (yangR n k (-u) T) p = (1 - u⁻¹ * u⁻¹) * T p) ∧
      (∀ (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n),
        op3Comm (embed12 (slSplitCasimir n k))
          (op3Add (embed13 (slSplitCasimir n k)) (embed23 (slSplitCasimir n k))) T p = 0 ∧
        op3Comm (op3Add (embed12 (slSplitCasimir n k)) (embed13 (slSplitCasimir n k)))
          (embed23 (slSplitCasimir n k)) T p = 0) ∧
      (∀ (u v : k), u ≠ 0 → v ≠ 0 → u ≠ v →
        ∀ (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n),
        op3Comm (embed12 (classicalR n k (u - v))) (embed13 (classicalR n k u)) T p +
        op3Comm (embed12 (classicalR n k (u - v))) (embed23 (classicalR n k v)) T p +
        op3Comm (embed13 (classicalR n k u)) (embed23 (classicalR n k v)) T p = 0)) ∧
    (∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      sl2ChevalleySplitCasimir k = slSplitCasimir 2 k ∧
      ∀ i j : Fin 2, sl2ChevalleyQuadCasimir k i j = ((3 : k) * (2 : k)⁻¹) * matId 2 k i j) := by
  sorry

end OMA.S_mo_285860
