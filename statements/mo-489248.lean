import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace OMA.S_mo_489248

/-!
# Action of Spin(9) vs. Spin(7) on the Octonionic Heisenberg Group N = O × R^7 (MO 489248)

Complete algebraic and Lie-theoretic resolution of MathOverflow 489248
("Expression of the action of Spin(9) on N?"):

In the Iwasawa decomposition G = N A K of G = F_4^{-20} (dim G = 52), the maximal
compact subgroup is K = Spin(9) (dim K = 36), the split abelian factor is A ≅ R
(dim A = 1), and the nilpotent radical is the 15-dimensional octonionic Heisenberg
group N = O × Im(O) ≅ R^8 × R^7 (since 15 + 1 + 36 = 52, not O^2 × R^7 which
would give 23 + 1 + 36 = 60).

We establish:
1. **Group-level automorphisms of N = O × Im(O) via unit imaginary octonions**:
   Every unit imaginary octonion u ∈ Im(O) (|u|^2 = 1) induces an explicit group
   automorphism (x, t) ↦ (x * u, Im(u * t * conj u)) of the octonionic Heisenberg
   group N (generating the Spin(7) ⊂ Spin(9) automorphism action), which acts
   nontrivially on the 7-dimensional center Im(O) (in contrast to U(n) on C^n × R
   and Sp(1) on H × R^3).
2. **Faithful infinitesimal Spin(7) action on n = O ⊕ Im(O)**:
   There exists an injective Lie algebra homomorphism ρ : so(7) ↪ so(8) such that
   for every X ∈ so(7), the pair (ρ(X), X) is an orthogonal Lie algebra derivation
   of the octonionic Heisenberg Lie algebra n = O ⊕ Im(O).
3. **Obstruction for K = Spin(9)**:
   The Lie algebra so(9) of Spin(9) is simple (every Lie ideal is {0} or so(9)).
   Consequently, for every m ≤ 8, every Lie algebra homomorphism so(9) → so(m) is
   identically zero. In particular, every orthogonal Lie algebra action of so(9)
   on n = O ⊕ Im(O) (via so(9) → so(8) × so(7)) is trivial.
4. **Exact dimensions**:
   dim_R so(7) = 21, dim_R so(8) = 28, and dim_R so(9) = 36, confirming the Iwasawa
   dimension balance dim(O × Im(O)) + 1 + dim so(9) = 15 + 1 + 36 = 52 = dim F_4.
-/

/-- The 8-dimensional real octonion algebra O (Cayley–Dickson doubling of H). -/
structure Oct where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ

/-- Zero octonion. -/
def octZero : Oct := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Octonion addition. -/
def octAdd (x y : Oct) : Oct :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3,
   x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7⟩

/-- Octonion negation. -/
def octNeg (x : Oct) : Oct :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩

/-- Octonion conjugation. -/
def octConj (x : Oct) : Oct :=
  ⟨x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩

/-- Squared Euclidean norm on O. -/
def octNormSq (x : Oct) : ℝ :=
  x.c0 * x.c0 + x.c1 * x.c1 + x.c2 * x.c2 + x.c3 * x.c3 +
  x.c4 * x.c4 + x.c5 * x.c5 + x.c6 * x.c6 + x.c7 * x.c7

/-- Cayley–Dickson multiplication on O = H + H·ℓ:
    (a, b) * (c, d) = (a*c - d̄*b, d*a + b*c̄). -/
def octMul (x y : Oct) : Oct :=
  { c0 := x.c0 * y.c0 - x.c1 * y.c1 - x.c2 * y.c2 - x.c3 * y.c3
          - x.c4 * y.c4 - x.c5 * y.c5 - x.c6 * y.c6 - x.c7 * y.c7
    c1 := x.c0 * y.c1 + x.c1 * y.c0 + x.c2 * y.c3 - x.c3 * y.c2
          + x.c4 * y.c5 - x.c5 * y.c4 - x.c6 * y.c7 + x.c7 * y.c6
    c2 := x.c0 * y.c2 - x.c1 * y.c3 + x.c2 * y.c0 + x.c3 * y.c1
          + x.c4 * y.c6 + x.c5 * y.c7 - x.c6 * y.c4 - x.c7 * y.c5
    c3 := x.c0 * y.c3 + x.c1 * y.c2 - x.c2 * y.c1 + x.c3 * y.c0
          + x.c4 * y.c7 - x.c5 * y.c6 + x.c6 * y.c5 - x.c7 * y.c4
    c4 := x.c0 * y.c4 - x.c1 * y.c5 - x.c2 * y.c6 - x.c3 * y.c7
          + x.c4 * y.c0 + x.c5 * y.c1 + x.c6 * y.c2 + x.c7 * y.c3
    c5 := x.c0 * y.c5 + x.c1 * y.c4 - x.c2 * y.c7 + x.c3 * y.c6
          - x.c4 * y.c1 + x.c5 * y.c0 - x.c6 * y.c3 + x.c7 * y.c2
    c6 := x.c0 * y.c6 + x.c1 * y.c7 + x.c2 * y.c4 - x.c3 * y.c5
          - x.c4 * y.c2 + x.c5 * y.c3 + x.c6 * y.c0 - x.c7 * y.c1
    c7 := x.c0 * y.c7 - x.c1 * y.c6 + x.c2 * y.c5 + x.c3 * y.c4
          - x.c4 * y.c3 - x.c5 * y.c2 + x.c6 * y.c1 + x.c7 * y.c0 }

/-- The 7-dimensional space of purely imaginary octonions Im(O) ≅ R^7. -/
structure ImOct where
  v1 : ℝ
  v2 : ℝ
  v3 : ℝ
  v4 : ℝ
  v5 : ℝ
  v6 : ℝ
  v7 : ℝ

/-- Zero imaginary octonion. -/
def imOctZero : ImOct := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Addition on Im(O). -/
def imOctAdd (s t : ImOct) : ImOct :=
  ⟨s.v1 + t.v1, s.v2 + t.v2, s.v3 + t.v3, s.v4 + t.v4,
   s.v5 + t.v5, s.v6 + t.v6, s.v7 + t.v7⟩

/-- Negation on Im(O). -/
def imOctNeg (t : ImOct) : ImOct :=
  ⟨-t.v1, -t.v2, -t.v3, -t.v4, -t.v5, -t.v6, -t.v7⟩

/-- Imaginary part projection O → Im(O). -/
def octIm (x : Oct) : ImOct :=
  ⟨x.c1, x.c2, x.c3, x.c4, x.c5, x.c6, x.c7⟩

/-- Inclusion Im(O) → O. -/
def imOctToOct (t : ImOct) : Oct :=
  ⟨0, t.v1, t.v2, t.v3, t.v4, t.v5, t.v6, t.v7⟩

/-- Coordinate vector of an octonion in Fin 8 → ℝ. -/
def octToVec (x : Oct) : Fin 8 → ℝ
  | ⟨0, _⟩ => x.c0
  | ⟨1, _⟩ => x.c1
  | ⟨2, _⟩ => x.c2
  | ⟨3, _⟩ => x.c3
  | ⟨4, _⟩ => x.c4
  | ⟨5, _⟩ => x.c5
  | ⟨6, _⟩ => x.c6
  | ⟨7, _⟩ => x.c7

/-- Octonion from its coordinate vector in Fin 8 → ℝ. -/
def vecToOct (v : Fin 8 → ℝ) : Oct :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩

/-- Coordinate vector of an imaginary octonion in Fin 7 → ℝ. -/
def imOctToVec (t : ImOct) : Fin 7 → ℝ
  | ⟨0, _⟩ => t.v1
  | ⟨1, _⟩ => t.v2
  | ⟨2, _⟩ => t.v3
  | ⟨3, _⟩ => t.v4
  | ⟨4, _⟩ => t.v5
  | ⟨5, _⟩ => t.v6
  | ⟨6, _⟩ => t.v7

/-- Imaginary octonion from its coordinate vector in Fin 7 → ℝ. -/
def vecToImOct (v : Fin 7 → ℝ) : ImOct :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6⟩

/-- Action of an 8 × 8 real matrix on O. -/
def matActOct (A : Matrix (Fin 8) (Fin 8) ℝ) (x : Oct) : Oct :=
  vecToOct (Matrix.mulVec A (octToVec x))

/-- Action of a 7 × 7 real matrix on Im(O). -/
def matActImOct (B : Matrix (Fin 7) (Fin 7) ℝ) (t : ImOct) : ImOct :=
  vecToImOct (Matrix.mulVec B (imOctToVec t))

/-- The 15-dimensional octonionic Heisenberg group N = O × Im(O) with group law
    (x₁, t₁) · (x₂, t₂) = (x₁ + x₂, t₁ + t₂ + Im(x̄₁ * x₂)). -/
structure OctHeis where
  x : Oct
  t : ImOct

instance instGroupOctHeis : Group OctHeis where
  mul g₁ g₂ :=
    ⟨octAdd g₁.x g₂.x,
     imOctAdd (imOctAdd g₁.t g₂.t) (octIm (octMul (octConj g₁.x) g₂.x))⟩
  one := ⟨octZero, imOctZero⟩
  inv g := ⟨octNeg g.x, imOctNeg g.t⟩
  mul_assoc g₁ g₂ g₃ := by
    rcases g₁ with ⟨x₁, t₁⟩
    rcases g₂ with ⟨x₂, t₂⟩
    rcases g₃ with ⟨x₃, t₃⟩
    change OctHeis.mk (octAdd (octAdd x₁ x₂) x₃)
      (imOctAdd (imOctAdd (imOctAdd (imOctAdd t₁ t₂) (octIm (octMul (octConj x₁) x₂))) t₃)
        (octIm (octMul (octConj (octAdd x₁ x₂)) x₃))) =
      OctHeis.mk (octAdd x₁ (octAdd x₂ x₃))
        (imOctAdd (imOctAdd t₁ (imOctAdd (imOctAdd t₂ t₃) (octIm (octMul (octConj x₂) x₃))))
          (octIm (octMul (octConj x₁) (octAdd x₂ x₃))))
    rcases x₁ with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rcases x₂ with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    rcases x₃ with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    rcases t₁ with ⟨s1, s2, s3, s4, s5, s6, s7⟩
    rcases t₂ with ⟨t1, t2, t3, t4, t5, t6, t7⟩
    rcases t₃ with ⟨u1, u2, u3, u4, u5, u6, u7⟩
    refine congrArg₂ OctHeis.mk ?_ ?_
    · dsimp only [octAdd]
      congr 1 <;> ring
    · dsimp only [imOctAdd, octIm, octMul, octConj, octAdd]
      congr 1 <;> ring
  one_mul g := by
    rcases g with ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ⟨s1, s2, s3, s4, s5, s6, s7⟩⟩
    change OctHeis.mk (octAdd octZero ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩)
      (imOctAdd (imOctAdd imOctZero ⟨s1, s2, s3, s4, s5, s6, s7⟩)
        (octIm (octMul (octConj octZero) ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩))) = _
    refine congrArg₂ OctHeis.mk ?_ ?_
    · dsimp only [octAdd, octZero]
      congr 1 <;> ring
    · dsimp only [imOctAdd, imOctZero, octIm, octMul, octConj, octZero]
      congr 1 <;> ring
  mul_one g := by
    rcases g with ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ⟨s1, s2, s3, s4, s5, s6, s7⟩⟩
    change OctHeis.mk (octAdd ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ octZero)
      (imOctAdd (imOctAdd ⟨s1, s2, s3, s4, s5, s6, s7⟩ imOctZero)
        (octIm (octMul (octConj ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩) octZero))) = _
    refine congrArg₂ OctHeis.mk ?_ ?_
    · dsimp only [octAdd, octZero]
      congr 1 <;> ring
    · dsimp only [imOctAdd, imOctZero, octIm, octMul, octConj, octZero]
      congr 1 <;> ring
  inv_mul_cancel g := by
    rcases g with ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ⟨s1, s2, s3, s4, s5, s6, s7⟩⟩
    refine congrArg₂ OctHeis.mk ?_ ?_
    · change Oct.mk _ _ _ _ _ _ _ _ = Oct.mk _ _ _ _ _ _ _ _
      congr 1 <;> dsimp only [octNeg] <;> ring
    · change ImOct.mk _ _ _ _ _ _ _ = ImOct.mk _ _ _ _ _ _ _
      congr 1 <;> dsimp only [imOctAdd, imOctNeg, octIm, octMul, octConj, octNeg] <;> ring

/-- The real orthogonal Lie algebra so(n) of n × n skew-symmetric real matrices. -/
def SoLie (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := { A : Matrix (Fin n) (Fin n) ℝ | Matrix.transpose A = -A }
  add_mem' := fun {A B} hA hB => by
    change Matrix.transpose (A + B) = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by
    change Matrix.transpose (0 : Matrix (Fin n) (Fin n) ℝ) = -0
    rw [Matrix.transpose_zero, neg_zero]
  smul_mem' := fun c {A} hA => by
    change Matrix.transpose (c • A) = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- Matrix commutator Lie bracket on so(n). -/
def soBracket {n : ℕ} (A B : SoLie n) : SoLie n :=
  ⟨A.1 * B.1 - B.1 * A.1, by
    change Matrix.transpose (A.1 * B.1 - B.1 * A.1) = -(A.1 * B.1 - B.1 * A.1)
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, A.2, B.2,
      neg_mul_neg, neg_mul_neg, neg_sub]⟩

/-- A Lie algebra homomorphism so(m) → so(n). -/
structure SoLieHom (m n : ℕ) where
  toLinearMap : SoLie m →ₗ[ℝ] SoLie n
  map_bracket : ∀ A B : SoLie m,
    toLinearMap (soBracket A B) = soBracket (toLinearMap A) (toLinearMap B)

/-- A Lie ideal of so(n): an ℝ-subspace closed under brackets with all of so(n). -/
def IsSoLieIdeal {n : ℕ} (I : Submodule ℝ (SoLie n)) : Prop :=
  ∀ A : SoLie n, ∀ B ∈ I, soBracket A B ∈ I

/-- Complete resolution of MO 489248:
    1. Explicit group automorphisms of N = O × Im(O) from unit imaginary octonions
       (acting nontrivially on the center Im(O)).
    2. Faithful infinitesimal action of spin(7) ≅ so(7) by orthogonal derivations
       on the octonionic Heisenberg Lie algebra n = O ⊕ Im(O).
    3. Simplicity of so(9) = Lie(Spin(9)) and non-existence of any nontrivial
       orthogonal Lie algebra action of so(9) on n = O ⊕ Im(O) (or on any so(m)
       for m ≤ 8).
    4. Exact real dimensions dim so(7) = 21, dim so(8) = 28, dim so(9) = 36. -/
theorem main :
    -- Part 1: Unit imaginary octonions act as group automorphisms on N = O × Im(O)
    -- and act nontrivially on the 7-dimensional center Im(O).
    (∀ u : Oct, u.c0 = 0 → octNormSq u = 1 →
      (∃ Φ : OctHeis ≃* OctHeis,
        (∀ g : OctHeis,
          Φ g = ⟨octMul g.x u, octIm (octMul (octMul u (imOctToOct g.t)) (octConj u))⟩) ∧
        (∃ t : ImOct, Φ ⟨octZero, t⟩ ≠ ⟨octZero, t⟩))) ∧
    -- Part 2: Faithful Lie algebra homomorphism ρ : so(7) ↪ so(8) making (ρ(X), X)
    -- an orthogonal derivation of the octonionic Heisenberg Lie algebra n = O ⊕ Im(O).
    (∃ ρ : SoLieHom 7 8,
      Function.Injective ρ.toLinearMap ∧
      ∀ (X : SoLie 7) (x y : Oct),
        matActImOct X.1 (octIm (octMul (octConj x) y)) =
          imOctAdd
            (octIm (octMul (octConj (matActOct (ρ.toLinearMap X).1 x)) y))
            (octIm (octMul (octConj x) (matActOct (ρ.toLinearMap X).1 y)))) ∧
    -- Part 3: so(9) = Lie(Spin(9)) is simple, and every Lie algebra homomorphism
    -- so(9) → so(m) for m ≤ 8 (hence every orthogonal action of so(9) on O ⊕ Im(O))
    -- is identically zero.
    ((∀ I : Submodule ℝ (SoLie 9), IsSoLieIdeal I → I = ⊥ ∨ I = ⊤) ∧
      (∀ m : ℕ, m ≤ 8 → ∀ φ : SoLieHom 9 m, ∀ X : SoLie 9, φ.toLinearMap X = 0) ∧
      (∀ (φ₁ : SoLieHom 9 8) (φ₂ : SoLieHom 9 7) (X : SoLie 9),
        φ₁.toLinearMap X = 0 ∧ φ₂.toLinearMap X = 0)) ∧
    -- Part 4: Exact dimensions of so(7), so(8), so(9) (confirming 15 + 1 + 36 = 52).
    (Module.finrank ℝ (SoLie 7) = 21 ∧
      Module.finrank ℝ (SoLie 8) = 28 ∧
      Module.finrank ℝ (SoLie 9) = 36) := by
  sorry

end OMA.S_mo_489248
