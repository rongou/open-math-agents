import FormalConjectures.GreensOpenProblems.«31»

/-!
Reduction R3 for Green's Open Problem 31 (the version for every finite abelian group).
Credit: @bigdegenenergy

Split by whether `G` is cyclic.
* H1 (cyclic case, provable now): for every `n > 0`, `ZMod n` has a Sidon set in the Babai–Sós
  sense of size `≥ 0.01 √n`. The classical route is an Erdős–Turán set `{2pk + (k² mod p)}`
  inside `[0, n/2)`. All of its pairwise sums are `< n`, so no wraparound happens in `ZMod n`.
* H2 (open remainder): the same bound for every non-cyclic finite abelian group.

Combination: a cyclic `G` is isomorphic to `ZMod (Nat.card G)` through `zmodAddCyclicAddEquiv`.
An additive isomorphism preserves both the Sidon property and the cardinality, so H1 covers
that case and H2 covers the rest.
-/

namespace OMA.R_Green31_green_31_variants_abelian_R3

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ S : Finset (ZMod n), Green31.IsGroupSidon (S : Set (ZMod n)) ∧
    (0.01 : ℝ) * Real.sqrt (n : ℝ) ≤ (S.card : ℝ)

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], ¬ IsAddCyclic G →
    ∃ S : Finset G, Green31.IsGroupSidon (S : Set G) ∧
      (0.01 : ℝ) * Real.sqrt (Fintype.card G : ℝ) ≤ (S.card : ℝ)

/-- An additive isomorphism carries Sidon sets (Babai–Sós sense) to Sidon sets. -/
theorem sidon_map {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    (S : Finset A) (hS : Green31.IsGroupSidon (S : Set A)) :
    Green31.IsGroupSidon ((S.map e.toEquiv.toEmbedding : Finset B) : Set B) := by
  intro a b c d ha hb hc hd h
  rw [Finset.mem_coe, Finset.mem_map] at ha hb hc hd
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨d', hd', rfl⟩ := hd
  have h' : a' + b' = c' + d' := by
    apply e.injective
    have h0 : e a' + e b' = e c' + e d' := h
    rw [map_add, map_add]
    exact h0
  rcases hS ha' hb' hc' hd' h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr (Or.inl ⟨by rw [h1], by rw [h2]⟩)
  · exact Or.inr (Or.inr ⟨by rw [h1], by rw [h2]⟩)

theorem main : H1 → H2 → type_of% @Green31.green_31.variants.abelian := by
  intro h1 h2 G _ _
  by_cases hc : IsAddCyclic G
  · have hpos : 0 < Nat.card G := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    obtain ⟨S, hS, hcard⟩ := h1 (Nat.card G) hpos
    let e : ZMod (Nat.card G) ≃+ G := zmodAddCyclicAddEquiv hc
    refine ⟨S.map e.toEquiv.toEmbedding, sidon_map e S hS, ?_⟩
    rw [Finset.card_map, ← Nat.card_eq_fintype_card]
    exact hcard
  · exact h2 G hc

end OMA.R_Green31_green_31_variants_abelian_R3
