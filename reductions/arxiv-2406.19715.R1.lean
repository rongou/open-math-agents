import OMAStatements.S_arxiv_2406_19715
import Mathlib

open scoped TensorProduct BigOperators

namespace OMA.R_arxiv_2406_19715_R1

open OMA.S_arxiv_2406_19715

private abbrev MonomialKey (n : ℕ) :=
  (Fin n → Fin (2 * n)) × (Fin n × Fin 2 → Bool)

private noncomputable def bosonPower (n : ℕ) (i : Fin n) : SuperPolynomial n :=
  TensorProduct.tmul ℂ ((MvPolynomial.X i : Commuting n) ^ (2 * n)) (1 : Anticommuting n)

private noncomputable def overflow (n : ℕ) : Submodule ℂ (SuperPolynomial n) :=
  Submodule.span ℂ {z | ∃ (i : Fin n) (a b : SuperPolynomial n),
    z = a * bosonPower n i * b}

private noncomputable def oddVariable (n : ℕ) (i : Fin n × Fin 2) : Anticommuting n :=
  ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ))

private noncomputable def boxMonomial (n : ℕ) (u : MonomialKey n) : SuperPolynomial n :=
  TensorProduct.tmul ℂ
    (∏ i : Fin n, (MvPolynomial.X i : Commuting n) ^ (u.1 i).val)
    ((List.ofFn fun i : Fin n ↦
      (if u.2 (i, 0) then oddVariable n (i, 0) else 1) *
      (if u.2 (i, 1) then oddVariable n (i, 1) else 1)).prod)

private noncomputable def powerSum (n : ℕ) (g : Fin 4 × Fin n) : SuperPolynomial n :=
  ∑ i : Fin n,
    let x := MvPolynomial.X i
    let θ := oddVariable n (i, 0)
    let ξ := oddVariable n (i, 1)
    let r := g.2.val
    match g.1.val with
    | 0 => TensorProduct.tmul ℂ (x ^ (2 * (r + 1))) 1
    | 1 => TensorProduct.tmul ℂ (x ^ (2 * r + 1)) θ
    | 2 => TensorProduct.tmul ℂ (x ^ (2 * r + 1)) ξ
    | _ => TensorProduct.tmul ℂ (x ^ (2 * r)) (θ * ξ)

private abbrev ColumnKey (n : ℕ) := MonomialKey n × (Fin 4 × Fin n) × MonomialKey n

private noncomputable def relationColumn (n : ℕ) (u : ColumnKey n) :
    SuperPolynomial n ⧸ overflow n :=
  (overflow n).mkQ (boxMonomial n u.1 * powerSum n u.2.1 * boxMonomial n u.2.2)

private noncomputable def relationMatrix {n : ℕ}
    (B : Module.Basis (MonomialKey n) ℂ (SuperPolynomial n ⧸ overflow n)) :
    Matrix (MonomialKey n) (ColumnKey n) ℂ :=
  fun i u ↦ B.equivFun (relationColumn n u) i

/-- Monomials in the truncated commuting box and the exterior generators give a basis. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ B : Module.Basis (MonomialKey n) ℂ (SuperPolynomial n ⧸ overflow n),
    ∀ u, B u = (overflow n).mkQ (boxMonomial n u)

/-- The powers of the commuting variables are consequences of the invariant relations. -/
def H2 : Prop :=
  ∀ n : ℕ, overflow n ≤ invariantRelations n

/-- In the truncated quotient the relation image is spanned by the polarized power-sum columns. -/
def H3 : Prop :=
  ∀ n : ℕ, (invariantRelations n).map (overflow n).mkQ =
    Submodule.span ℂ (Set.range (relationColumn n))

/-- The rank of the explicit power-sum matrix has the conjectural codimension. -/
def H4 : Prop :=
  ∀ (n : ℕ) (B : Module.Basis (MonomialKey n) ℂ (SuperPolynomial n ⧸ overflow n)),
    (∀ u, B u = (overflow n).mkQ (boxMonomial n u)) →
      (relationMatrix B).rank + 4 ^ n * n.factorial = Fintype.card (MonomialKey n)

theorem rank_of_relation_columns {n : ℕ}
    (B : Module.Basis (MonomialKey n) ℂ (SuperPolynomial n ⧸ overflow n)) :
    (relationMatrix B).rank = Module.finrank ℂ
      (Submodule.span ℂ (Set.range (relationColumn n))) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have h : Set.range (relationMatrix B).col =
      B.equivFun.toLinearMap '' Set.range (relationColumn n) := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨relationColumn n u, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
  rw [h, ← Submodule.map_span, B.equivFun.finrank_map_eq]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2406_19715.main := by
  intro h1 h2 h3 h4 n
  obtain ⟨B, hB⟩ := h1 n
  have hfin := Module.Finite.of_basis B
  have hdim := Module.finrank_eq_card_basis B
  have hdim' := Submodule.finrank_quotient_add_finrank
    ((invariantRelations n).map (overflow n).mkQ)
  have hequiv := Submodule.quotientQuotientEquivQuotient
    (overflow n) (invariantRelations n) (h2 n)
  have hrank := h4 n B hB
  rw [rank_of_relation_columns B, ← h3 n] at hrank
  rw [hequiv.finrank_eq, hdim] at hdim'
  omega

end OMA.R_arxiv_2406_19715_R1
