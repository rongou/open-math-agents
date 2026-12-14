import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Equivalence of James's and Mathas's Bases of the Specht Module (`mo-481298`)

For a partition `λ` of `n` and any commutative ring `R`, we compare:
1. **James's construction** of the Specht module `S^λ_James` inside the permutation module
   `M^λ = x_λ · R[S_n]`, spanned by polytabloids `e_t = x_λ · y_λ · t` with standard basis
   `{ e_s | s ∈ Std(λ) }`.
2. **Mathas's cellular / Murphy construction** (Ch. 3, §2 of *Iwahori–Hecke Algebras and
   Schur Algebras of the Symmetric Group*, at `q = 1`), where `S^λ_Mathas` is the quotient
   `M^λ / (M^λ ∩ H^{▷ λ})` with standard basis `{ x_λ · t + H^{▷ λ} | t ∈ Std(λ) }`.

We formalize the exact relationship between the two constructions and their standard bases:
- Over any commutative ring `R`, the `S_n`-invariant tabloid pairing on `M^λ` vanishes on
  `S^λ_James × (M^λ ∩ H^{▷ λ})` and descends to a perfect `S_n`-invariant pairing between
  `S^λ_James` and `S^λ_Mathas` whose matrix in the two standard bases is unitriangular with
  respect to the dominance order on standard tableaux; hence `S^λ_Mathas ≅ Hom_R(S^λ_James, R)`
  as right `R[S_n]`-modules, with Mathas's basis unitriangularly equivalent to the dual of
  James's polytabloid basis.
- Over `ℚ`, the canonical projection `S^λ_James ↪ M^λ ↠ S^λ_Mathas` is a direct
  `ℚ[S_n]`-module isomorphism.
- Over `ZMod 3`, for `n = 3` and `λ = (2, 1)`, no `ZMod 3[S_3]`-module isomorphism exists
  between `S^λ_James` and `S^λ_Mathas`, showing that dualization is sharp in general.
-/

namespace OMA.S_mo_481298

/-- A partition of `n` as a weakly decreasing list of positive natural numbers summing to `n`. -/
structure Partition (n : ℕ) where
  parts : List ℕ
  pos : ∀ p ∈ parts, 0 < p
  sorted : parts.Pairwise (· ≥ ·)
  sum_eq : parts.sum = n

/-- Dominance partial order `μ ⊵ λ` on partitions of `n`. -/
def Partition.dominates {n : ℕ} (μ lam : Partition n) : Prop :=
  ∀ k : ℕ, (lam.parts.take k).sum ≤ (μ.parts.take k).sum

/-- Row index of box `b : Fin n` in the row-major enumeration of the Young diagram of `λ`. -/
def rowOf {n : ℕ} (lam : Partition n) (b : Fin n) : ℕ :=
  ((List.range lam.parts.length).find? (fun r => b.val < (lam.parts.take (r + 1)).sum)).getD 0

/-- Column index of box `b : Fin n` in the row-major enumeration of the Young diagram of `λ`. -/
def colOf {n : ℕ} (lam : Partition n) (b : Fin n) : ℕ :=
  b.val - (lam.parts.take (rowOf lam b)).sum

/-- A `λ`-tableau `t : Equiv.Perm (Fin n)` (mapping entry `k` to box `t k`) is row-standard
if entries strictly increase from left to right along every row. -/
def IsRowStandard {n : ℕ} (lam : Partition n) (t : Equiv.Perm (Fin n)) : Prop :=
  ∀ b₁ b₂ : Fin n, rowOf lam b₁ = rowOf lam b₂ → colOf lam b₁ < colOf lam b₂ →
    t.symm b₁ < t.symm b₂

instance instDecidableIsRowStandard {n : ℕ} (lam : Partition n) (t : Equiv.Perm (Fin n)) :
    Decidable (IsRowStandard lam t) := by
  unfold IsRowStandard
  infer_instance

/-- A `λ`-tableau `t` is column-standard if entries strictly increase from top to bottom
along every column. -/
def IsColStandard {n : ℕ} (lam : Partition n) (t : Equiv.Perm (Fin n)) : Prop :=
  ∀ b₁ b₂ : Fin n, colOf lam b₁ = colOf lam b₂ → rowOf lam b₁ < rowOf lam b₂ →
    t.symm b₁ < t.symm b₂

/-- A `λ`-tableau is standard if it is both row-standard and column-standard. -/
def IsStandard {n : ℕ} (lam : Partition n) (t : Equiv.Perm (Fin n)) : Prop :=
  IsRowStandard lam t ∧ IsColStandard lam t

/-- The subtype of standard `λ`-tableaux. -/
abbrev StdTableau {n : ℕ} (lam : Partition n) := { t : Equiv.Perm (Fin n) // IsStandard lam t }

/-- Dominance order `t ⊴ s` on `λ`-tableaux: for every entry threshold `k` and row bound `r`,
the number of entries `≤ k` in rows `≤ r` of `t` is at most that in `s`. -/
def tableauDom {n : ℕ} (lam : Partition n) (t s : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : Fin n, ∀ r : ℕ,
    (Finset.univ.filter (fun x : Fin n => x ≤ k ∧ rowOf lam (t x) ≤ r)).card ≤
    (Finset.univ.filter (fun x : Fin n => x ≤ k ∧ rowOf lam (s x) ≤ r)).card

/-- The row symmetrizer `x_λ = ∑_{w ∈ S_λ} w` in `R[S_n]`. -/
noncomputable def rowSymm (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) => ∀ b : Fin n, rowOf lam (w b) = rowOf lam b),
    MonoidAlgebra.single w (1 : R)

/-- The column antisymmetrizer `y_λ = ∑_{w ∈ C_λ} sgn(w) · w` in `R[S_n]`. -/
noncomputable def colAntisymm (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) => ∀ b : Fin n, colOf lam (w b) = colOf lam b),
    MonoidAlgebra.single w ((Equiv.Perm.sign w : ℤ) : R)

/-- The tabloid generator `x_λ · t` in `R[S_n]` associated to a tableau `t`. -/
noncomputable def tabloidElem (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n)
    (t : Equiv.Perm (Fin n)) : MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  rowSymm R lam * MonoidAlgebra.single t (1 : R)

/-- James's polytabloid `e_t = x_λ · y_λ · t` in `R[S_n]`. -/
noncomputable def polytabloid (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n)
    (t : Equiv.Perm (Fin n)) : MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  rowSymm R lam * colAntisymm R lam * MonoidAlgebra.single t (1 : R)

/-- The permutation module `M^λ = x_λ · R[S_n]` as an `R`-submodule of `R[S_n]`. -/
noncomputable def permModule (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) :
    Submodule R (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  Submodule.span R (Set.range (tabloidElem R lam))

/-- James's Specht module `S^λ_James` as an `R`-submodule of `R[S_n]`, spanned by polytabloids. -/
noncomputable def jamesSpecht (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) :
    Submodule R (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  Submodule.span R (Set.range (polytabloid R lam))

/-- Mathas's dominance ideal `H^{▷ λ}` in `R[S_n]`, the two-sided ideal generated by
`x_μ` for all partitions `μ` strictly dominating `λ`. -/
noncomputable def dominanceIdeal (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) :
    Submodule R (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  Submodule.span R { a : MonoidAlgebra R (Equiv.Perm (Fin n)) |
    ∃ (μ : Partition n) (u v : Equiv.Perm (Fin n)),
      μ.dominates lam ∧ μ ≠ lam ∧
      a = MonoidAlgebra.single u (1 : R) * rowSymm R μ * MonoidAlgebra.single v (1 : R) }

/-- Mathas's Specht module `S^λ_Mathas = M^λ / (M^λ ∩ H^{▷ λ})` (Mathas Ch. 3, §2). -/
abbrev mathasSpecht (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) :=
  permModule R lam ⧸ (dominanceIdeal R lam).comap (permModule R lam).subtype

/-- The standard tabloid class `m_t = x_λ · t + H^{▷ λ}` in Mathas's Specht module. -/
noncomputable def mathasElem (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n)
    (t : Equiv.Perm (Fin n)) : mathasSpecht R lam :=
  Submodule.Quotient.mk ⟨tabloidElem R lam t, Submodule.subset_span ⟨t, rfl⟩⟩

/-- The polytabloid `e_t` viewed as an element of James's Specht module `S^λ_James`. -/
noncomputable def jamesElem (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n)
    (t : Equiv.Perm (Fin n)) : jamesSpecht R lam :=
  ⟨polytabloid R lam t, Submodule.subset_span ⟨t, rfl⟩⟩

/-- The canonical `S_n`-invariant symmetric bilinear tabloid pairing on `R[S_n]`, computed by
summing products of coefficients over all row-standard `λ`-tableaux. -/
noncomputable def tabloidPairing (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n)
    (a b : MonoidAlgebra R (Equiv.Perm (Fin n))) : R :=
  ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) => IsRowStandard lam w),
    a.coeff w * b.coeff w

/-- The partition `(2, 1)` of `3`. -/
def partition21 : Partition 3 where
  parts := [2, 1]
  pos := by simp
  sorted := by simp
  sum_eq := rfl

/-- Right multiplication by `g ∈ S_n` on `R[S_n]`. -/
noncomputable def rightMul (R : Type*) [CommRing R] {n : ℕ} (g : Equiv.Perm (Fin n))
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) : MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  a * MonoidAlgebra.single g (1 : R)

/-- Main theorem (`mo-481298`): Exact equivalence between James's polytabloid basis of
`S^λ_James` and Mathas's cellular/Murphy basis of `S^λ_Mathas`:

1. For every commutative ring `R`, `n : ℕ`, and partition `λ` of `n`:
   - `{ e_s | s ∈ Std(λ) }` is an `R`-basis of `S^λ_James`, and `{ m_t | t ∈ Std(λ) }` is an
     `R`-basis of `S^λ_Mathas`.
   - The `S_n`-invariant tabloid pairing vanishes on `S^λ_James × (M^λ ∩ H^{▷ λ})`, inducing a
     canonical `S_n`-equivariant `R`-linear isomorphism `Φ : S^λ_Mathas ≃ₗ[R] (S^λ_James →ₗ[R] R)`
     given by `Φ([b])(a) = ⟨a, b⟩`.
   - Under `Φ`, the pairing matrix `P(s, t) = Φ(m_t)(e_s)` is unitriangular with respect to the
     dominance order (`P(s, s) = 1`, and `P(s, t) = 0` whenever `¬ tableauDom λ t s`), so Mathas's
     basis is unitriangularly equivalent to the dual of James's standard polytabloid basis.
2. Over `ℚ`, for every `n : ℕ` and partition `λ` of `n`, `S^λ_James ⊆ M^λ` projects
   isomorphically onto `S^λ_Mathas` via a right `ℚ[S_n]`-equivariant `ℚ`-linear equivalence.
3. Over `ZMod 3`, for `n = 3` and `λ = (2, 1)`, there is no right `ZMod 3[S_3]`-equivariant
   `ZMod 3`-linear equivalence between `S^λ_James` and `S^λ_Mathas`. -/
theorem main :
    (∀ (R : Type) [CommRing R] (n : ℕ) (lam : Partition n),
      (LinearIndependent R (fun s : StdTableau lam => jamesElem R lam s.1) ∧
        Submodule.span R (Set.range (fun s : StdTableau lam => jamesElem R lam s.1)) = ⊤) ∧
      (LinearIndependent R (fun t : StdTableau lam => mathasElem R lam t.1) ∧
        Submodule.span R (Set.range (fun t : StdTableau lam => mathasElem R lam t.1)) = ⊤) ∧
      (∀ (a : jamesSpecht R lam) (b : permModule R lam),
        b.1 ∈ dominanceIdeal R lam → tabloidPairing R lam a.1 b.1 = 0) ∧
      (∃ Φ : mathasSpecht R lam ≃ₗ[R] (jamesSpecht R lam →ₗ[R] R),
        (∀ (b : permModule R lam) (a : jamesSpecht R lam),
          Φ (Submodule.Quotient.mk b) a = tabloidPairing R lam a.1 b.1) ∧
        (∀ (b : permModule R lam) (a : jamesSpecht R lam) (g : Equiv.Perm (Fin n))
            (hb : rightMul R g b.1 ∈ permModule R lam) (ha : rightMul R g a.1 ∈ jamesSpecht R lam),
          Φ (Submodule.Quotient.mk ⟨rightMul R g b.1, hb⟩) ⟨rightMul R g a.1, ha⟩ =
            Φ (Submodule.Quotient.mk b) a) ∧
        (∀ s : StdTableau lam, Φ (mathasElem R lam s.1) (jamesElem R lam s.1) = 1) ∧
        (∀ s t : StdTableau lam, ¬ tableauDom lam t.1 s.1 →
          Φ (mathasElem R lam t.1) (jamesElem R lam s.1) = 0))) ∧
    (∀ (n : ℕ) (lam : Partition n),
      ∃ Ψ : jamesSpecht ℚ lam ≃ₗ[ℚ] mathasSpecht ℚ lam,
        (∀ (a : jamesSpecht ℚ lam) (ha : a.1 ∈ permModule ℚ lam),
          Ψ a = Submodule.Quotient.mk ⟨a.1, ha⟩) ∧
        (∀ (a : jamesSpecht ℚ lam) (g : Equiv.Perm (Fin n))
            (ha : rightMul ℚ g a.1 ∈ jamesSpecht ℚ lam)
            (hM : rightMul ℚ g a.1 ∈ permModule ℚ lam),
          Ψ ⟨rightMul ℚ g a.1, ha⟩ = Submodule.Quotient.mk ⟨rightMul ℚ g a.1, hM⟩)) ∧
    (¬ ∃ Ψ : jamesSpecht (ZMod 3) partition21 ≃ₗ[ZMod 3] mathasSpecht (ZMod 3) partition21,
      ∀ (a : jamesSpecht (ZMod 3) partition21) (g : Equiv.Perm (Fin 3))
          (ha : rightMul (ZMod 3) g a.1 ∈ jamesSpecht (ZMod 3) partition21)
          (b : permModule (ZMod 3) partition21)
          (hb : rightMul (ZMod 3) g b.1 ∈ permModule (ZMod 3) partition21),
        Ψ a = Submodule.Quotient.mk b →
          Ψ ⟨rightMul (ZMod 3) g a.1, ha⟩ = Submodule.Quotient.mk ⟨rightMul (ZMod 3) g b.1, hb⟩) := by
  sorry

end OMA.S_mo_481298
