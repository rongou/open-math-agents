-- Credit: @dynamicwebpaige
import OMAStatements.S_opg_linear_hypergraphs_with_dimension_3

/-!
# Reduction R1 for `opg-linear-hypergraphs-with-dimension-3`

Zero-strengthening split of `OMA.S_opg_linear_hypergraphs_with_dimension_3.main`
(de Fraysseix, Ossona de Mendez, and Rosenstiehl, Graph Drawing 2007 Conjecture 2).

First we descend from an arbitrary universe `V : Type u` to `Type 0` via a bijection
`H.vertexSet ≃ Fin m`, preserving all five hypotheses and reflecting
`hasIntersectionRepresentation`. Then we apply exact case analysis (`by_cases`) on the
Levi incidence graph `SimpleGraph.fromRel (incidenceLT H)`:

* `H1`: Every connected component of the Levi incidence graph is either acyclic/unicyclic
  (deleting at most one Levi edge makes it acyclic) or has at most 4 hyperedges. This covers
  all finite linear hyperforests (Berge-acyclic linear hypergraphs), all finite unicyclic
  linear hypergraphs, all finite linear hypergraphs with at most 4 hyperedges, and all
  disjoint unions thereof.
* `H2`: The exact negation of the `H1` condition (at least one connected component cannot be
  made acyclic by removing a single Levi edge and contains at least 5 hyperedges).
-/

namespace OMA.R_opg_linear_hypergraphs_with_dimension_3_R1

open OMA.S_opg_linear_hypergraphs_with_dimension_3

private lemma transfer_equiv_fin {V : Type*} (H : Hypergraph V) (hfin : H.vertexSet.Finite)
    (hne : ∀ e ∈ H.edgeSet, e.Nonempty)
    (hcov : ⋃₀ H.edgeSet = H.vertexSet)
    (hlin : ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton)
    (hdim : dimensionAtMostThree H) :
    ∃ (m : ℕ) (H' : Hypergraph (Fin m)),
      H'.vertexSet.Finite ∧
      (∀ e ∈ H'.edgeSet, e.Nonempty) ∧
      ⋃₀ H'.edgeSet = H'.vertexSet ∧
      (∀ e ∈ H'.edgeSet, ∀ f ∈ H'.edgeSet, e ≠ f → (e ∩ f).Subsingleton) ∧
      dimensionAtMostThree H' ∧
      (hasIntersectionRepresentation H' → hasIntersectionRepresentation H) := by
  have : Finite H.vertexSet := hfin.to_subtype
  obtain ⟨m, ⟨φ⟩⟩ := Finite.exists_equiv_fin H.vertexSet
  let toE : Set V → Set (Fin m) := fun e => {i : Fin m | (φ.symm i).1 ∈ e}
  let H' : Hypergraph (Fin m) :=
    { vertexSet := Set.univ
      edgeSet := toE '' H.edgeSet
      subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _ }
  have htoE_inj : ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, toE e = toE f → e = f := by
    intro e he f hf hef
    ext x
    constructor
    · intro hx
      have hxv : x ∈ H.vertexSet := H.subset_vertexSet_of_mem_edgeSet he hx
      have hi : φ ⟨x, hxv⟩ ∈ toE e := by simp [toE, hx]
      rw [hef] at hi
      simpa [toE] using hi
    · intro hx
      have hxv : x ∈ H.vertexSet := H.subset_vertexSet_of_mem_edgeSet hf hx
      have hi : φ ⟨x, hxv⟩ ∈ toE f := by simp [toE, hx]
      rw [← hef] at hi
      simpa [toE] using hi
  let vEquiv : H.vertexSet ≃ H'.vertexSet :=
    φ.trans (Equiv.Set.univ (Fin m)).symm
  let eEquiv : H.edgeSet ≃ H'.edgeSet :=
    Equiv.ofBijective
      (fun e => ⟨toE e.1, ⟨e.1, e.2, rfl⟩⟩)
      ⟨fun e₁ e₂ h => Subtype.ext (htoE_inj e₁.1 e₁.2 e₂.1 e₂.2 (congrArg Subtype.val h)),
       by
         rintro ⟨e', e, he, rfl⟩
         exact ⟨⟨e, he⟩, rfl⟩⟩
  have hinc : ∀ (v : H.vertexSet) (e : H.edgeSet),
      (vEquiv v).1 ∈ (eEquiv e).1 ↔ v.1 ∈ e.1 := by
    intro v e
    change φ v ∈ toE e.1 ↔ v.1 ∈ e.1
    simp [toE]
  refine ⟨m, H', Set.finite_univ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨x, hx⟩ := hne e he
    have hxv : x ∈ H.vertexSet := H.subset_vertexSet_of_mem_edgeSet he hx
    exact ⟨φ ⟨x, hxv⟩, by simp [toE, hx]⟩
  · ext i
    simp only [H', Set.mem_sUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hv : (φ.symm i).1 ∈ ⋃₀ H.edgeSet := by
      rw [hcov]
      exact (φ.symm i).2
    obtain ⟨e, he, hmem⟩ := Set.mem_sUnion.mp hv
    exact ⟨toE e, ⟨e, he, rfl⟩, hmem⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ hne' i hi j hj
    have hef : e ≠ f := fun h => hne' (congrArg toE h)
    have hsub := hlin e he f hf hef
    have heq : (φ.symm i).1 = (φ.symm j).1 := hsub hi hj
    exact φ.symm.injective (Subtype.ext heq)
  · obtain ⟨rank, hrank⟩ := hdim
    let ψ : (H'.vertexSet ⊕ H'.edgeSet) ≃ (H.vertexSet ⊕ H.edgeSet) :=
      Equiv.sumCongr vEquiv.symm eEquiv.symm
    refine ⟨fun i => ψ.toEmbedding.trans (rank i), ?_⟩
    intro a b
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    rw [← hrank (ψ a) (ψ b)]
    cases a with
    | inl v' =>
      cases b with
      | inl w' => simp [incidenceLT, ψ]
      | inr e' =>
        have h := hinc (vEquiv.symm v') (eEquiv.symm e')
        simpa [incidenceLT, ψ] using h
    | inr e' =>
      cases b with
      | inl w' => simp [incidenceLT, ψ]
      | inr f' => simp [incidenceLT, ψ]
  · rintro ⟨shape', htri', hedge', hcov'⟩
    refine ⟨vEquiv.toEmbedding.trans shape', ?_, ?_, ?_⟩
    · intro v
      exact htri' (vEquiv v)
    · intro e
      obtain ⟨z, hz⟩ := hedge' (eEquiv e)
      refine ⟨z, fun v => ?_⟩
      simpa [hinc v e] using hz (vEquiv v)
    · intro z ⟨v, hv⟩
      obtain ⟨e', he'⟩ := hcov' z ⟨vEquiv v, hv⟩
      refine ⟨eEquiv.symm e', fun w hw => ?_⟩
      have hw' : (vEquiv w).1 ∈ e'.1 := he' (vEquiv w) hw
      have h := hinc w (eEquiv.symm e')
      rw [eEquiv.apply_symm_apply] at h
      exact h.mp hw'

/-- Solved regime at `Type 0`: every connected component of the Levi incidence graph is
acyclic or unicyclic (deleting at most one Levi edge leaves it acyclic) or contains at most
4 hyperedges. -/
def H1 : Prop :=
  ∀ (V : Type) (H : Hypergraph V),
    (∀ c : (SimpleGraph.fromRel (incidenceLT H)).ConnectedComponent,
      (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
      {e : H.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4) →
    H.vertexSet.Finite →
    (∀ e ∈ H.edgeSet, e.Nonempty) →
    ⋃₀ H.edgeSet = H.vertexSet →
    (∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton) →
    dimensionAtMostThree H →
    hasIntersectionRepresentation H

/-- Remaining open core at `Type 0`: the exact negation of the `H1` condition. -/
def H2 : Prop :=
  ∀ (V : Type) (H : Hypergraph V),
    ¬ (∀ c : (SimpleGraph.fromRel (incidenceLT H)).ConnectedComponent,
      (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
      {e : H.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4) →
    H.vertexSet.Finite →
    (∀ e ∈ H.edgeSet, e.Nonempty) →
    ⋃₀ H.edgeSet = H.vertexSet →
    (∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton) →
    dimensionAtMostThree H →
    hasIntersectionRepresentation H

theorem main : H1 → H2 → type_of% @OMA.S_opg_linear_hypergraphs_with_dimension_3.main := by
  intro h1 h2 V H hfin hne hcov hlin hdim
  obtain ⟨m, H', hfin', hne', hcov', hlin', hdim', hback⟩ :=
    transfer_equiv_fin H hfin hne hcov hlin hdim
  apply hback
  by_cases hcase :
      ∀ c : (SimpleGraph.fromRel (incidenceLT H')).ConnectedComponent,
        (∃ e : Sym2 c.supp, (c.toSimpleGraph.deleteEdges {e}).IsAcyclic) ∨
        {e : H'.edgeSet | Sum.inr e ∈ c.supp}.ncard ≤ 4
  · exact h1 (Fin m) H' hcase hfin' hne' hcov' hlin' hdim'
  · exact h2 (Fin m) H' hcase hfin' hne' hcov' hlin' hdim'

end OMA.R_opg_linear_hypergraphs_with_dimension_3_R1
