import Mathlib

/-!
# Kac's conjecture on quasifree orbits of a linear group and of its contragredient

Source: https://mathoverflow.net/questions/289073

Let `𝔽` be an algebraically closed field of characteristic `0`, let `G ⊆ GL(V)` be a linear
algebraic group acting on a finite-dimensional vector space `V`, and let `V*` be the
contragredient representation. A point `x` is quasifree if its stabilizer `G_x` contains no
nontrivial torus. Write `V₀` and `(V*)₀` for the sets of quasifree points. For a `G`-stable
constructible set `X`, `μ(X)` is the largest dimension of the geometric quotients in a
Rosenlicht decomposition of `X`. V. G. Kac (Infinite root systems, representations of graphs and
invariant theory, Invent. Math. 56 (1980), 57-92, Conjecture (*) in Section 2.4) conjectured:

**Conjecture (*).** The sets of `G`-orbits in `V₀` and in `(V*)₀` have the same cardinality, and
`μ(V₀) = μ((V*)₀)`.

The source asks whether this has been proved; the asker would already be content with knowing
that `V₀` is nonempty exactly when `(V*)₀` is. Kac proves the analogue for orbits of `G(𝔽_q)`
over finite fields (Lemma 2.11), and both equalities when `G` is solvable or has finitely many
orbits on `V` (Proposition 2.6 c); in general the conjecture is open. `main` states the
conjecture. A disproof is an algebraic subgroup `G` of some `GL_n` over an algebraically closed
field of characteristic `0` for which one of the two equalities fails.

Formalization. `V = 𝔽ⁿ` is `Fin n → k` and `G` is a subgroup of `GL (Fin n) k` that is
Zariski closed: it is the set of invertible matrices whose entries are common zeros of a set of
polynomials in the `n²` entries. `G` acts on `V` by `g • v = g v` and on `V*` by
`g • ξ = (g⁻¹)ᵀ ξ`, the contragredient action in the dual basis. The stabilizer of `x` contains a
nontrivial torus if and only if it contains the image of a nontrivial cocharacter, and every
cocharacter of `GL_n` has the form `t ↦ P diag(t^{a_1}, …, t^{a_n}) P⁻¹` with `P` invertible and
`a ∈ ℤⁿ`, nontrivial exactly when `a ≠ 0`. So `x` is quasifree if there are no such `P` and
`a ≠ 0` for which every `P diag(t^{a_i}) P⁻¹` with `t ∈ 𝔽ˣ` lies in `G` and fixes `x`. The
dimension of a subset of `𝔽ⁿ` is the dimension of its Zariski closure, i.e. the Krull dimension
of `𝔽[x_1, …, x_n] / I(X)` with `I(X)` the ideal of polynomials vanishing on `X`; it is `⊥` for
the empty set. Refining a Rosenlicht decomposition of `X` by orbit dimension shows that
`μ(X) = max_s (dim X^(s) - s)`, where `X^(s)` is the set of points of `X` whose orbit has
dimension `s`. Since `X^(s)` contains an orbit of dimension `s` whenever it is nonempty,
`μ(X) ≥ m` holds exactly when `s + m ≤ dim X^(s)` for some `s`. The second part of `main` asks
this to hold for `V₀` and `(V*)₀` for the same `m`, which says that `μ(V₀) = μ((V*)₀)` and that
`V₀` and `(V*)₀` are empty together. The cardinality of the set of quasifree orbits is
`Cardinal.mk` of the set of orbits through quasifree points. All types live in `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_289073

def IsAlgebraicSubgroup (k : Type) [Field k] (n : ℕ) (G : Subgroup (GL (Fin n) k)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n × Fin n) k), ∀ g : GL (Fin n) k,
    g ∈ G ↔ ∀ f ∈ S, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) k) p.1 p.2) f = 0

def stdAct {k : Type} [Field k] {n : ℕ} (g : GL (Fin n) k) (v : Fin n → k) : Fin n → k :=
  Matrix.mulVec (g : Matrix (Fin n) (Fin n) k) v

def dualAct {k : Type} [Field k] {n : ℕ} (g : GL (Fin n) k) (v : Fin n → k) : Fin n → k :=
  Matrix.mulVec (Matrix.transpose ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) v

def IsQuasifree {k : Type} [Field k] {n : ℕ} (G : Subgroup (GL (Fin n) k))
    (act : GL (Fin n) k → (Fin n → k) → Fin n → k) (x : Fin n → k) : Prop :=
  ¬ ∃ (P : GL (Fin n) k) (a : Fin n → ℤ), a ≠ 0 ∧ ∀ t : kˣ, ∃ g ∈ G,
    (g : Matrix (Fin n) (Fin n) k) = (P : Matrix (Fin n) (Fin n) k) *
      Matrix.diagonal (fun i => ((t ^ a i : kˣ) : k)) *
        ((P⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) ∧ act g x = x

def orbitOf {k : Type} [Field k] {n : ℕ} (G : Subgroup (GL (Fin n) k))
    (act : GL (Fin n) k → (Fin n → k) → Fin n → k) (x : Fin n → k) : Set (Fin n → k) :=
  {y | ∃ g ∈ G, act g x = y}

def quasifreeOrbits {k : Type} [Field k] {n : ℕ} (G : Subgroup (GL (Fin n) k))
    (act : GL (Fin n) k → (Fin n → k) → Fin n → k) : Set (Set (Fin n → k)) :=
  {O | ∃ x, IsQuasifree G act x ∧ O = orbitOf G act x}

noncomputable def zariskiDim {k : Type} [Field k] {n : ℕ} (X : Set (Fin n → k)) :
    WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin n) k ⧸ MvPolynomial.vanishingIdeal k X)

def quasifreeStratum {k : Type} [Field k] {n : ℕ} (G : Subgroup (GL (Fin n) k))
    (act : GL (Fin n) k → (Fin n → k) → Fin n → k) (s : ℕ) : Set (Fin n → k) :=
  {x | IsQuasifree G act x ∧ zariskiDim (orbitOf G act x) = ((s : ℕ∞) : WithBot ℕ∞)}

def ModalityAtLeast {k : Type} [Field k] {n : ℕ} (G : Subgroup (GL (Fin n) k))
    (act : GL (Fin n) k → (Fin n → k) → Fin n → k) (m : ℕ) : Prop :=
  ∃ s : ℕ, (((s + m : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ zariskiDim (quasifreeStratum G act s)

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ)
    (G : Subgroup (GL (Fin n) k)), IsAlgebraicSubgroup k n G →
      Cardinal.mk (quasifreeOrbits G stdAct) = Cardinal.mk (quasifreeOrbits G dualAct) ∧
        ∀ m : ℕ, ModalityAtLeast G stdAct m ↔ ModalityAtLeast G dualAct m := by
  sorry

end OMA.S_mo_289073
