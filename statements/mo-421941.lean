import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.ZMod.Basic

/-!
# Non-Noetherian Cartier Isomorphism (MathOverflow 421941)

For a prime `p`, let `R = 𝔽_p[x_i : i ∈ I]` be the polynomial algebra over `𝔽_p = ZMod p`
in an arbitrary (possibly infinite, non-Noetherian, e.g. `I = ℕ`) linearly ordered set of
variables `I`.

The answer to MathOverflow 421941 is **yes** (both the explicit computation for
`𝔽_p[x₁, x₂, …]` and the filtered-colimit bootstrap for ind-smooth `𝔽_p`-algebras hold):
1. **Explicit non-Noetherian Cartier isomorphism**: In every degree `q : ℕ`, the inverse
   Cartier operator `C⁻¹ : Ω^q_R → Ω^q_R` defined on basis forms by
   `C⁻¹(f dx_{i₁} ∧ ⋯ ∧ dx_{i_q}) = f^p (x_{i₁}^{p-1} dx_{i₁}) ∧ ⋯ ∧ (x_{i_q}^{p-1} dx_{i_q})`
   is additive, Frobenius-semilinear, lands in de Rham cocycles `ker d^q`, and induces an
   isomorphism `Ω^q_R ≃ H^q(Ω^•_R)` (injective and surjective modulo coboundaries).
2. **Filtered-colimit bootstrap**: For any directed system of cochain complexes `C_j^•`
   and directed system of abelian groups `A_j` with a compatible family of cocycle-valued
   homomorphisms `Φ_j : A_j → ker d_j^q`, if `Φ_j` induces a bijection `A_j ≃ H^q(C_j^•)`
   at every stage `j`, then the induced map on the filtered colimit `colim A_j → H^q(colim C_j^•)`
   is also a bijection.
-/

namespace OMA.S_mo_421941

universe u

open MvPolynomial

/-- Degree-`q` algebraic de Rham forms `Ω^q_{𝔽_p[x_i : i ∈ I]}` represented as finitely
supported `R`-linear combinations of basis wedge products `dx_s` indexed by `q`-element
subsets `s : Finset I`. -/
abbrev DeRhamForm (p : ℕ) (I : Type u) (q : ℕ) : Type u :=
  { s : Finset I // s.card = q } →₀ MvPolynomial I (ZMod p)

/-- The Koszul sign `(-1)^{|{i ∈ s : i < j}|}` arising from wedging `dx_j` on the left
of `dx_s`. -/
def wedgeSign (p : ℕ) {I : Type u} [LinearOrder I] (j : I) (s : Finset I) : ZMod p :=
  (-1 : ZMod p) ^ (s.filter (· < j)).card

/-- The algebraic de Rham exterior differential `d : Ω^q_R → Ω^{q+1}_R` on
`R = 𝔽_p[x_i : i ∈ I]`. -/
noncomputable def deRhamDiff (p : ℕ) {I : Type u} [LinearOrder I] (q : ℕ)
    (ω : DeRhamForm p I q) : DeRhamForm p I (q + 1) :=
  ω.sum fun s f =>
    (f.vars \ s.1).attach.sum fun j =>
      have hj : j.1 ∉ s.1 := (Finset.mem_sdiff.mp j.2).2
      Finsupp.single ⟨insert j.1 s.1, by rw [Finset.card_insert_of_notMem hj, s.2]⟩
        (MvPolynomial.C (wedgeSign p j.1 s.1) * MvPolynomial.pderiv j.1 f)

/-- The inverse Cartier map `C⁻¹ : Ω^q_R → Ω^q_R`, sending
`f dx_s ↦ f^p (∏ i ∈ s, x_i^{p-1}) dx_s`. -/
noncomputable def invCartier (p : ℕ) {I : Type u} (q : ℕ)
    (ω : DeRhamForm p I q) : DeRhamForm p I q :=
  ω.sum fun s f =>
    Finsupp.single s (f ^ p * ∏ i ∈ s.1, MvPolynomial.X i ^ (p - 1))

/-- A directed system of abelian groups indexed by a preorder `J`. -/
structure DirectedGroup (J : Type u) [Preorder J] where
  obj : J → Type u
  [inst : ∀ j, AddCommGroup (obj j)]
  map : ∀ {j k}, j ≤ k → obj j →+ obj k
  map_id : ∀ j (x : obj j), map le_rfl x = x
  map_comp : ∀ {j k l} (hjk : j ≤ k) (hkl : k ≤ l) (x : obj j),
    map hkl (map hjk x) = map (hjk.trans hkl) x

instance {J : Type u} [Preorder J] (G : DirectedGroup J) (j : J) : AddCommGroup (G.obj j) :=
  G.inst j

/-- A directed system of cochain complexes of abelian groups indexed by a preorder `J`. -/
structure DirectedComplex (J : Type u) [Preorder J] where
  term : ℕ → DirectedGroup J
  d : ∀ (j : J) (q : ℕ), (term q).obj j →+ (term (q + 1)).obj j
  d_comp_d : ∀ (j : J) (q : ℕ) (x : (term q).obj j), d j (q + 1) (d j q x) = 0
  map_d : ∀ {j k} (h : j ≤ k) (q : ℕ) (x : (term q).obj j),
    (term (q + 1)).map h (d j q x) = d k q ((term q).map h x)

/-- Equivalence relation defining the filtered colimit of a directed system of abelian groups. -/
def ColimRel {J : Type u} [Preorder J] (G : DirectedGroup J) :
    (Σ j : J, G.obj j) → (Σ j : J, G.obj j) → Prop :=
  fun x y => ∃ (m : J) (hx : x.1 ≤ m) (hy : y.1 ≤ m), G.map hx x.2 = G.map hy y.2

/-- A cocycle-valued morphism from a directed system of abelian groups `A` into degree `q`
of a directed system of cochain complexes `C`. -/
structure DirectedCocycleMap {J : Type u} [Preorder J]
    (A : DirectedGroup J) (C : DirectedComplex J) (q : ℕ) where
  toFun : ∀ j, A.obj j →+ (C.term q).obj j
  d_toFun : ∀ j x, C.d j q (toFun j x) = 0
  comm : ∀ {j k} (h : j ≤ k) (x : A.obj j),
    (C.term q).map h (toFun j x) = toFun k (A.map h x)

/-- At stage `j`, `Φ.toFun j` induces an isomorphism `A_j ≃ H^q(C_j^•)`. -/
def StageCohomologyIso {J : Type u} [Preorder J]
    {A : DirectedGroup J} {C : DirectedComplex J} {q : ℕ}
    (Φ : DirectedCocycleMap A C q) (j : J) : Prop :=
  (match q with
    | 0 => ∀ x, Φ.toFun j x = 0 → x = 0
    | q' + 1 => ∀ x y, Φ.toFun j x = C.d j q' y → x = 0) ∧
  (match q with
    | 0 => ∀ z, C.d j 0 z = 0 → ∃ x, Φ.toFun j x = z
    | q' + 1 => ∀ z, C.d j (q' + 1) z = 0 → ∃ x y, z = Φ.toFun j x + C.d j q' y)

/-- On the filtered colimit, `colim Φ` induces an isomorphism `colim A ≃ H^q(colim C)`. -/
def ColimCohomologyIso {J : Type u} [Preorder J]
    {A : DirectedGroup J} {C : DirectedComplex J} {q : ℕ}
    (Φ : DirectedCocycleMap A C q) : Prop :=
  (match q with
    | 0 => ∀ (j : J) (x : A.obj j),
        ColimRel (C.term 0) ⟨j, Φ.toFun j x⟩ ⟨j, 0⟩ →
        ColimRel A ⟨j, x⟩ ⟨j, 0⟩
    | q' + 1 => ∀ (j k : J) (x : A.obj j) (y : (C.term q').obj k),
        ColimRel (C.term (q' + 1)) ⟨j, Φ.toFun j x⟩ ⟨k, C.d k q' y⟩ →
        ColimRel A ⟨j, x⟩ ⟨j, 0⟩) ∧
  (match q with
    | 0 => ∀ (j : J) (z : (C.term 0).obj j),
        ColimRel (C.term 1) ⟨j, C.d j 0 z⟩ ⟨j, 0⟩ →
        ∃ (k : J) (x : A.obj k),
          ColimRel (C.term 0) ⟨j, z⟩ ⟨k, Φ.toFun k x⟩
    | q' + 1 => ∀ (j : J) (z : (C.term (q' + 1)).obj j),
        ColimRel (C.term (q' + 2)) ⟨j, C.d j (q' + 1) z⟩ ⟨j, 0⟩ →
        ∃ (k : J) (x : A.obj k) (y : (C.term q').obj k),
          ColimRel (C.term (q' + 1)) ⟨j, z⟩ ⟨k, Φ.toFun k x + C.d k q' y⟩)

/-- Main theorem for MathOverflow 421941:
1. For any prime `p`, any linearly ordered variable set `I` (including infinite non-Noetherian
   cases such as `I = ℕ`), and any degree `q : ℕ`, the de Rham differential satisfies `d ∘ d = 0`
   and the inverse Cartier map `C⁻¹ : Ω^q_R → Ω^q_R` is additive, Frobenius-semilinear, lands
   in cocycles, and induces an isomorphism `Ω^q_R ≃ H^q(Ω^•_R)`.
2. For any nonempty directed system of cochain complexes `C` and directed system of abelian
   groups `A` with a cocycle-valued map `Φ`, if `Φ_j : A_j → H^q(C_j^•)` is an isomorphism at
   every stage `j`, then `colim Φ : colim A → H^q(colim C)` is an isomorphism. -/
theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (I : Type u) [LinearOrder I] (q : ℕ),
      (∀ ω : DeRhamForm p I q, deRhamDiff p (q + 1) (deRhamDiff p q ω) = 0) ∧
      (∀ ω₁ ω₂ : DeRhamForm p I q,
        invCartier p q (ω₁ + ω₂) = invCartier p q ω₁ + invCartier p q ω₂) ∧
      (∀ (f : MvPolynomial I (ZMod p)) (ω : DeRhamForm p I q),
        invCartier p q (f • ω) = (f ^ p) • invCartier p q ω) ∧
      (∀ ω : DeRhamForm p I q, deRhamDiff p q (invCartier p q ω) = 0) ∧
      (match q with
        | 0 => ∀ ω : DeRhamForm p I 0, invCartier p 0 ω = 0 → ω = 0
        | q' + 1 => ∀ (ω : DeRhamForm p I (q' + 1)) (η : DeRhamForm p I q'),
            invCartier p (q' + 1) ω = deRhamDiff p q' η → ω = 0) ∧
      (match q with
        | 0 => ∀ ω : DeRhamForm p I 0, deRhamDiff p 0 ω = 0 →
            ∃ τ : DeRhamForm p I 0, invCartier p 0 τ = ω
        | q' + 1 => ∀ ω : DeRhamForm p I (q' + 1), deRhamDiff p (q' + 1) ω = 0 →
            ∃ (τ : DeRhamForm p I (q' + 1)) (η : DeRhamForm p I q'),
              ω = invCartier p (q' + 1) τ + deRhamDiff p q' η)) ∧
    (∀ (J : Type u) [Preorder J] [IsDirected J (· ≤ ·)]
      (A : DirectedGroup J) (C : DirectedComplex J) (q : ℕ)
      (Φ : DirectedCocycleMap A C q),
      (∀ j : J, StageCohomologyIso Φ j) → ColimCohomologyIso Φ) := by
  sorry

end OMA.S_mo_421941
