import OMAStatements.S_hartsfield_ringel_antimagic_conjecture

-- Reduction hartsfield-ringel-antimagic-conjecture.R3 of Hartsfield–Ringel antimagic graph conjecture
-- Credit: @amsator
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
High maximum-degree cut orthogonal to card-R1 (65530) and regular-R2 (65551).

Literature: graphs with a vertex of degree at least `n - 3` are known to be antimagic
(listed in the problem brief / arXiv:2603.02956 survey). Encoded on `Fin n` as
`∃ v, n ≤ G.degree v + 3` to avoid Nat subtraction underflow.

`Prop` H-goals on `Fin n`; glue via `overFinIso` + `Antimagic` congruence along `≃g`.

* H1 — some vertex with `n ≤ deg + 3`.
* H2 — all degrees satisfy `deg + 3 < n`.
-/

namespace OMA.R_hartsfield_ringel_antimagic_conjecture_R3

open SimpleGraph
open OMA.S_hartsfield_ringel_antimagic_conjecture

/-- High max-degree graphs on `Fin n` (connected, not K₂). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
      ¬ Nonempty (SimpleGraph.Iso G (⊤ : SimpleGraph (Fin 2))) →
      (∃ v, n ≤ G.degree v + 3) → Antimagic G

/-- Remaining graphs: every degree satisfies `deg + 3 < n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
      ¬ Nonempty (SimpleGraph.Iso G (⊤ : SimpleGraph (Fin 2))) →
      (∀ v, G.degree v + 3 < n) → Antimagic G

lemma antimagic_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (hG : Antimagic G) :
    Antimagic H := by
  classical
  obtain ⟨l, hBij, hSum⟩ := hG
  let l' : Sym2 W → ℕ := fun e => l (e.map (⇑φ.symm))
  have hcard : G.edgeFinset.card = H.edgeFinset.card := φ.card_edgeFinset_eq
  refine ⟨l', ?bij, ?sums⟩
  · let ε : G.edgeSet ≃ H.edgeSet := φ.mapEdgeSet
    have hIcc : Set.Icc (1 : ℕ) H.edgeFinset.card = Set.Icc 1 G.edgeFinset.card := by
      rw [hcard]
    have hl' (e : H.edgeSet) : l' (e : Sym2 W) = l (ε.symm e : Sym2 V) := by
      simp only [l', ε, Iso.mapEdgeSet, Hom.mapEdgeSet]; rfl
    refine ⟨?mapsTo, ?injOn, ?surjOn⟩
    · intro e he
      have : l' e = l (ε.symm ⟨e, he⟩) := hl' ⟨e, he⟩
      rw [this, hIcc]
      exact hBij.mapsTo (ε.symm ⟨e, he⟩).property
    · intro e₁ he₁ e₂ he₂ hl
      have hEq : l (ε.symm ⟨e₁, he₁⟩) = l (ε.symm ⟨e₂, he₂⟩) := by
        simpa [hl' ⟨e₁, he₁⟩, hl' ⟨e₂, he₂⟩] using hl
      have hsym : (ε.symm ⟨e₁, he₁⟩ : Sym2 V) = ε.symm ⟨e₂, he₂⟩ :=
        hBij.injOn (ε.symm ⟨e₁, he₁⟩).property (ε.symm ⟨e₂, he₂⟩).property hEq
      have : (⟨e₁, he₁⟩ : H.edgeSet) = ⟨e₂, he₂⟩ := by
        calc
          (⟨e₁, he₁⟩ : H.edgeSet) = ε (ε.symm ⟨e₁, he₁⟩) := (ε.apply_symm_apply _).symm
          _ = ε (ε.symm ⟨e₂, he₂⟩) := congrArg ε (Subtype.ext hsym)
          _ = ⟨e₂, he₂⟩ := ε.apply_symm_apply _
      exact congrArg Subtype.val this
    · intro y hy
      rw [hIcc] at hy
      obtain ⟨x, hx, rfl⟩ := hBij.surjOn hy
      refine ⟨ε ⟨x, hx⟩, (ε ⟨x, hx⟩).property, ?_⟩
      have := hl' (ε ⟨x, hx⟩)
      simp only [this, Equiv.symm_apply_apply]
  · intro u v huv
    have hne : φ.symm u ≠ φ.symm v := fun h => huv (φ.symm.injective h)
    have hsum := hSum _ _ hne
    have hpush (w : W) :
        ∑ e ∈ H.incidenceFinset w, l' e =
          ∑ e ∈ G.incidenceFinset (φ.symm w), l e := by
      let fEmb : Sym2 V ↪ Sym2 W :=
        ⟨Sym2.map (⇑φ), Sym2.map.injective φ.injective⟩
      have himg :
          H.incidenceFinset w =
            (G.incidenceFinset (φ.symm w)).map fEmb := by
        ext e
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_incidenceFinset,
          mem_incidenceSet, fEmb]
        constructor
        · intro ⟨he, hw⟩
          refine ⟨e.map (⇑φ.symm), ⟨(φ.symm.map_mem_edgeSet_iff).2 he,
            (Sym2.mem_map).2 ⟨w, hw, rfl⟩⟩, ?_⟩
          simp [Sym2.map_map, Function.comp_def]
        · rintro ⟨e', ⟨he', hw'⟩, rfl⟩
          exact ⟨(φ.map_mem_edgeSet_iff).2 he',
            (Sym2.mem_map).2 ⟨φ.symm w, hw', φ.apply_symm_apply w⟩⟩
      rw [himg, Finset.sum_map]
      refine Finset.sum_congr rfl fun e _ => ?_
      change l ((Sym2.map (⇑φ) e).map (⇑φ.symm)) = l e
      simp [Sym2.map_map, Function.comp_def]
    exact fun hEq => hsum (by simpa [hpush] using hEq)

lemma antimagic_iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    Antimagic G ↔ Antimagic H :=
  ⟨antimagic_of_iso φ, antimagic_of_iso φ.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_hartsfield_ringel_antimagic_conjecture.main := by
  intro hHiDeg hLoDeg V _ G hConn hNotK2
  classical
  have hc : Fintype.card V = Fintype.card V := rfl
  let φ : G ≃g G.overFin hc := G.overFinIso hc
  have hConnFin : (G.overFin hc).Connected := (Iso.connected_iff φ).1 hConn
  have hNotFin : ¬ Nonempty (SimpleGraph.Iso (G.overFin hc) (⊤ : SimpleGraph (Fin 2))) := by
    intro ⟨ψ⟩
    exact hNotK2 ⟨ψ.comp φ⟩
  -- `overFin` inherits decidable adjacency from classical on Fin.
  haveI : DecidableRel (G.overFin hc).Adj := Classical.decRel _
  by_cases hHi : ∃ v, Fintype.card V ≤ (G.overFin hc).degree v + 3
  · exact (antimagic_iso_iff φ).2 (hHiDeg _ (G.overFin hc) hConnFin hNotFin hHi)
  · have hLo : ∀ v, (G.overFin hc).degree v + 3 < Fintype.card V := by
      intro v; exact lt_of_not_ge (fun h => hHi ⟨v, h⟩)
    exact (antimagic_iso_iff φ).2 (hLoDeg _ (G.overFin hc) hConnFin hNotFin hLo)

end OMA.R_hartsfield_ringel_antimagic_conjecture_R3
