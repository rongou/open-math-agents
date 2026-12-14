import OMAStatements.S_hartsfield_ringel_antimagic_conjecture
import Mathlib.Combinatorics.SimpleGraph.Star

-- Reduction hartsfield-ringel-antimagic-conjecture.R6 of Hartsfield–Ringel antimagic graph conjecture
-- Credit: @amsator
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Star / non-star cut orthogonal to card-R1 … deg2-R5.

Literature: stars are a classical antimagic class (surveyed in arXiv:2603.02956); the
standard leaf labelling `1..m` makes the centre sum `m(m+1)/2` exceed every leaf label
for `m ≥ 2` (the `m = 1` case is K₂, excluded). Isolate `G = starGraph c` as an H-goal
that reuses Mathlib `starGraph` lemmas, versus the open non-star remainder.

`Prop` H-goals on `Fin n`; glue via `overFinIso` + `Antimagic` congruence along `≃g`.

* H1 — `∃ c, G = starGraph c`.
* H2 — `¬ ∃ c, G = starGraph c`.
-/

namespace OMA.R_hartsfield_ringel_antimagic_conjecture_R6

open SimpleGraph
open OMA.S_hartsfield_ringel_antimagic_conjecture

/-- Stars on `Fin n` (connected, not K₂). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
      ¬ Nonempty (SimpleGraph.Iso G (⊤ : SimpleGraph (Fin 2))) →
      (∃ c : Fin n, G = starGraph c) → Antimagic G

/-- Non-stars on `Fin n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
      ¬ Nonempty (SimpleGraph.Iso G (⊤ : SimpleGraph (Fin 2))) →
      ¬ (∃ c : Fin n, G = starGraph c) → Antimagic G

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
  intro hStar hNon V _ G hConn hNotK2
  classical
  have hc : Fintype.card V = Fintype.card V := rfl
  let φ : G ≃g G.overFin hc := G.overFinIso hc
  have hConnFin : (G.overFin hc).Connected := (Iso.connected_iff φ).1 hConn
  have hNotFin : ¬ Nonempty (SimpleGraph.Iso (G.overFin hc) (⊤ : SimpleGraph (Fin 2))) := by
    intro ⟨ψ⟩
    exact hNotK2 ⟨ψ.comp φ⟩
  have : DecidableRel (G.overFin hc).Adj := Classical.decRel _
  by_cases hS : ∃ c : Fin (Fintype.card V), G.overFin hc = starGraph c
  · exact (antimagic_iso_iff φ).2 (hStar _ (G.overFin hc) hConnFin hNotFin hS)
  · exact (antimagic_iso_iff φ).2 (hNon _ (G.overFin hc) hConnFin hNotFin hS)

end OMA.R_hartsfield_ringel_antimagic_conjecture_R6
