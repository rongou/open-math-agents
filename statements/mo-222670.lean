import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic

namespace OMA.S_mo_222670

/-- The `2g`-dimensional symplectic vector space `A = Jac(X)[2] ≅ 𝔽₂^g × 𝔽₂^g`. -/
abbrev SymplecticSpace (g : ℕ) := (Fin g → ZMod 2) × (Fin g → ZMod 2)

/-- The canonical nondegenerate alternating Weil pairing `ω : A × A → 𝔽₂`. -/
def weilPairing (g : ℕ) (x y : SymplecticSpace g) : ZMod 2 :=
  ∑ i : Fin g, (x.1 i * y.2 i + x.2 i * y.1 i)

/-- The `A`-torsor of theta characteristics: quadratic refinements `q : A → 𝔽₂`
of the Weil pairing `ω`. -/
abbrev ThetaChar (g : ℕ) :=
  { q : SymplecticSpace g → ZMod 2 //
    ∀ x y : SymplecticSpace g, q (x + y) = q x + q y + weilPairing g x y }

/-- The regular translation action of `A` on `ThetaChar g`. -/
def thetaTranslate (g : ℕ) (v : SymplecticSpace g) (q : ThetaChar g) : ThetaChar g :=
  ⟨fun x => q.1 x + weilPairing g v x, by
    intro x y
    dsimp only
    rw [q.2 x y]
    have hlin : weilPairing g v (x + y) = weilPairing g v x + weilPairing g v y := by
      simp only [weilPairing, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
      ring
    rw [hlin]
    ring⟩

/-- Sign character `(-1)^z ∈ ℤ` for `z ∈ 𝔽₂`. -/
def signZ (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

/-- Sign character `(-1)^z ∈ ℚ` for `z ∈ 𝔽₂`. -/
def signQ (z : ZMod 2) : ℚ :=
  if z = 0 then 1 else -1

/-- The intrinsic Arf/Gauss sum `∑_{x ∈ A} (-1)^{q(x)} ∈ ℤ` of a theta characteristic `q`. -/
def thetaSum (g : ℕ) (q : ThetaChar g) : ℤ :=
  ∑ x : SymplecticSpace g, signZ (q.1 x)

/-- A theta characteristic is even iff its Arf/Gauss sum equals `+2^g`. -/
def IsEvenTheta (g : ℕ) (q : ThetaChar g) : Prop :=
  thetaSum g q = (2 : ℤ) ^ g

/-- A theta characteristic is odd iff its Arf/Gauss sum equals `-2^g`. -/
def IsOddTheta (g : ℕ) (q : ThetaChar g) : Prop :=
  thetaSum g q = -((2 : ℤ) ^ g)

/-- Elements of the finite Heisenberg group `H_g` (central extension of `A` by `{±1} ≅ 𝔽₂`). -/
abbrev HeisElem (g : ℕ) := ZMod 2 × (Fin g → ZMod 2) × (Fin g → ZMod 2)

/-- Group multiplication in the Heisenberg group `H_g`. -/
def heisMul (g : ℕ) (h₁ h₂ : HeisElem g) : HeisElem g :=
  (h₁.1 + h₂.1 + ∑ i : Fin g, h₁.2.2 i * h₂.2.1 i, h₁.2.1 + h₂.2.1, h₁.2.2 + h₂.2.2)

/-- The `2^g`-dimensional Schrödinger representation of `H_g` on `ℚ^{𝔽₂^g}`
(modeling `H⁰(Jac(X), O(2Θ))`). -/
def schrodingerOp (g : ℕ) (h : HeisElem g) :
    Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ :=
  Matrix.of fun x y =>
    if y = x + h.2.1 then signQ (h.1 + ∑ i : Fin g, h.2.2 i * y i) else 0

/-- The unique `2`-torsion coordinate `v_q ∈ A` classifying `q ∈ ThetaChar g` relative to
the standard refinement `(a, b) ↦ a · b`. -/
def thetaVec (g : ℕ) (q : ThetaChar g) : SymplecticSpace g :=
  (fun i => q.1 (0, Pi.single i 1), fun i => q.1 (Pi.single i 1, 0))

/-- The canonical Heisenberg operator `T_q ∈ End(H⁰(2Θ))` associated to a theta
characteristic `q`. -/
def thetaOp (g : ℕ) (q : ThetaChar g) :
    Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ :=
  schrodingerOp g (0, (thetaVec g q).1, (thetaVec g q).2)

/-- Frobenius inner product `tr(Mᵀ N)` on `End(ℚ^{𝔽₂^g})`. -/
def matInner (g : ℕ) (M N : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) : ℚ :=
  ∑ x : Fin g → ZMod 2, ∑ y : Fin g → ZMod 2, M x y * N x y

/-- Complete correspondence between the `A`-torsor of theta characteristics (with its
even/odd Arf decomposition) and the Heisenberg group action on `W = H⁰(Jac(X), O(2Θ))`:
1. Regular `A`-torsor structure on `ThetaChar g`, intrinsic Arf dichotomy
   (`IsEvenTheta g q ∨ IsOddTheta g q`, mutually exclusive), and exact even/odd counts
   `2 * |Even| = 2^g (2^g + 1)` and `2 * |Odd| = 2^g (2^g - 1)`.
2. `schrodingerOp g` is a group representation of `H_g` lifting the projective `A`-action
   with commutator controlled by the Weil pairing `ω`.
3. `thetaOp g` embeds `ThetaChar g` into `End(W)` as an orthogonal basis of simultaneous
   eigenvectors of the projective `A`-action (with `A`-torsor translation matching
   Heisenberg multiplication up to sign).
4. Exact parity-symmetry correspondence:
   - `q` is even iff `(thetaOp g q)ᵀ = thetaOp g q` iff `(thetaOp g q)^2 = 1`;
   - `q` is odd iff `(thetaOp g q)ᵀ = -thetaOp g q` iff `(thetaOp g q)^2 = -1`.
5. Explicit Fourier decomposition of `Sym(W)` (spanned by even theta characteristics) and
   `Alt(W)` (spanned by odd theta characteristics). -/
theorem main :
    ∀ g : ℕ,
      -- (1) Regular A-torsor, Arf dichotomy, and exact counts
      (∀ q₁ q₂ : ThetaChar g, ∃! v : SymplecticSpace g, thetaTranslate g v q₁ = q₂) ∧
      (∀ q : ThetaChar g, (IsEvenTheta g q ∨ IsOddTheta g q) ∧ ¬ (IsEvenTheta g q ∧ IsOddTheta g q)) ∧
      (∃ (eEven : Fintype { q : ThetaChar g // IsEvenTheta g q })
         (eOdd : Fintype { q : ThetaChar g // IsOddTheta g q }),
        2 * @Fintype.card _ eEven = 2 ^ g * (2 ^ g + 1) ∧
        2 * @Fintype.card _ eOdd = 2 ^ g * (2 ^ g - 1)) ∧
      -- (2) Heisenberg representation law
      (∀ h₁ h₂ : HeisElem g,
        schrodingerOp g h₁ * schrodingerOp g h₂ = schrodingerOp g (heisMul g h₁ h₂)) ∧
      -- (3) Eigenvectors of projective A-action, torsor equivariance, and orthogonality
      (∀ (q : ThetaChar g) (h : HeisElem g),
        schrodingerOp g h * thetaOp g q =
          signQ (weilPairing g (h.2.1, h.2.2) (thetaVec g q)) •
            (thetaOp g q * schrodingerOp g h)) ∧
      (∀ (v : SymplecticSpace g) (q : ThetaChar g),
        thetaOp g (thetaTranslate g v q) =
          signQ (∑ i : Fin g, v.2 i * (thetaVec g q).1 i) •
            (schrodingerOp g (0, v.1, v.2) * thetaOp g q)) ∧
      (∀ q₁ q₂ : ThetaChar g,
        (q₁ = q₂ → matInner g (thetaOp g q₁) (thetaOp g q₂) = (2 : ℚ) ^ g) ∧
        (q₁ ≠ q₂ → matInner g (thetaOp g q₁) (thetaOp g q₂) = 0)) ∧
      -- (4) Even/Odd <-> Symmetric/Skew-symmetric and Square = ±1
      (∀ q : ThetaChar g,
        (IsEvenTheta g q ↔ (thetaOp g q).transpose = thetaOp g q) ∧
        (IsEvenTheta g q ↔ thetaOp g q * thetaOp g q = 1) ∧
        (IsOddTheta g q ↔ (thetaOp g q).transpose = -(thetaOp g q)) ∧
        (IsOddTheta g q ↔ thetaOp g q * thetaOp g q = -1)) ∧
      -- (5) Explicit Fourier expansion on Sym(W) and Alt(W)
      (∀ M : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ,
        (M.transpose = M →
          ∃ s : Finset (ThetaChar g), (∀ q ∈ s, IsEvenTheta g q) ∧
            ((2 : ℚ) ^ g) • M = ∑ q ∈ s, matInner g M (thetaOp g q) • thetaOp g q) ∧
        (M.transpose = -M →
          ∃ s : Finset (ThetaChar g), (∀ q ∈ s, IsOddTheta g q) ∧
            ((2 : ℚ) ^ g) • M = ∑ q ∈ s, matInner g M (thetaOp g q) • thetaOp g q)) := by
  sorry

end OMA.S_mo_222670
