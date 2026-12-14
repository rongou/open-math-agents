import OMAStatements.S_mo_153208
import Mathlib

/-!
# MathOverflow 153208 — Special-Case Reduction (Matchings, Stars, and Complement Duality)

Credit: @bigdegenenergy

We decompose MathOverflow 153208 (`Aut(𝒫ₙ)` is trivial for `n ≥ 5`) into:
- `H1`: Every automorphism `φ` of the subgraph poset `𝒫ₙ` (`n ≥ 5`) fixes every matching
  (maximum degree at most `1`) and every star (all edges incident to a common vertex).
  Note that `5 ≤ n` is sharp already for `H1`: on `n = 4`, the star `K_{1,3}` is swapped with
  its complement `K_3 ⊔ K_1` by the nontrivial automorphism of `𝒫_4`, whereas for `n ≥ 5`
  upper-cover counts separate `P_3` from `2K_2` and `K_{1,3}` from `K_3`, fixing all matchings
  (`P_3`-free graphs) and all stars (`{2K_2, K_3}`-free graphs).
- `H2`: The complementary open case for graphs `G` such that neither `G` nor its complement `Gᶜ`
  is a matching or a star.

In `main`, we establish complement duality of `𝒫ₙ`: on `Fin n`, injective graph homomorphisms
are bijective on vertices, so `Sub G H ↔ Sub Hᶜ Gᶜ`. Conjugating any poset automorphism `φ` by
graph complementation produces a dual poset automorphism `X ↦ (φ Xᶜ)ᶜ`, allowing `H1` to fix all
co-matchings and co-stars (including `K_{n-1} ⊔ K_1`) as well before invoking `H2` on the
remaining graphs.
-/

namespace OMA.R_mo_153208_R2

open OMA.S_mo_153208

/-- Special case: for `n ≥ 5`, every automorphism of the subgraph poset fixes all matchings
(every vertex has at most one neighbor) and all stars (all edges share a common vertex). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ φ : SimpleGraph (Fin n) → SimpleGraph (Fin n),
    (∀ G H : SimpleGraph (Fin n), Sub G H ↔ Sub (φ G) (φ H)) →
    (∀ H : SimpleGraph (Fin n), ∃ G : SimpleGraph (Fin n), Nonempty (φ G ≃g H)) →
    ∀ G : SimpleGraph (Fin n),
      ((∀ v u w : Fin n, G.Adj v u → G.Adj v w → u = w) ∨
        (∃ c : Fin n, ∀ u v : Fin n, G.Adj u v → u = c ∨ v = c)) →
      Nonempty (φ G ≃g G)

/-- Complementary open remainder: for `n ≥ 5`, every automorphism of the subgraph poset fixes
every graph `G` such that neither `G` nor its complement `Gᶜ` is a matching or a star. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ φ : SimpleGraph (Fin n) → SimpleGraph (Fin n),
    (∀ G H : SimpleGraph (Fin n), Sub G H ↔ Sub (φ G) (φ H)) →
    (∀ H : SimpleGraph (Fin n), ∃ G : SimpleGraph (Fin n), Nonempty (φ G ≃g H)) →
    ∀ G : SimpleGraph (Fin n),
      (¬ ∀ v u w : Fin n, G.Adj v u → G.Adj v w → u = w) →
      (¬ ∃ c : Fin n, ∀ u v : Fin n, G.Adj u v → u = c ∨ v = c) →
      (¬ ∀ v u w : Fin n, Gᶜ.Adj v u → Gᶜ.Adj v w → u = w) →
      (¬ ∃ c : Fin n, ∀ u v : Fin n, Gᶜ.Adj u v → u = c ∨ v = c) →
      Nonempty (φ G ≃g G)

lemma iso_compl {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : Nonempty (G ≃g H)) : Nonempty (Gᶜ ≃g Hᶜ) := by
  obtain ⟨e⟩ := h
  refine ⟨{ toEquiv := e.toEquiv, map_rel_iff' := ?_ }⟩
  intro u v
  simp only [SimpleGraph.compl_adj, ne_eq, e.toEquiv.injective.eq_iff, e.map_rel_iff']

lemma sub_compl {n : ℕ} {G H : SimpleGraph (Fin n)} (h : Sub G H) : Sub Hᶜ Gᶜ := by
  obtain ⟨f, hf⟩ := h
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨⟨e.symm, ?_⟩, e.symm.injective⟩
  intro u v huv
  rw [SimpleGraph.compl_adj] at huv ⊢
  refine ⟨e.symm.injective.ne huv.1, fun hadj => huv.2 ?_⟩
  have hmap := f.map_adj hadj
  have hu : f (e.symm u) = u := Equiv.ofBijective_apply_symm_apply f _ u
  have hv : f (e.symm v) = v := Equiv.ofBijective_apply_symm_apply f _ v
  rwa [hu, hv] at hmap

lemma sub_compl_iff {n : ℕ} (G H : SimpleGraph (Fin n)) : Sub G H ↔ Sub Hᶜ Gᶜ :=
  ⟨sub_compl, fun h => by simpa only [compl_compl] using sub_compl h⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_153208.main := by
  intro h1 h2 n hn φ hφ hs G
  by_cases hG_match : ∀ v u w : Fin n, G.Adj v u → G.Adj v w → u = w
  · exact h1 n hn φ hφ hs G (Or.inl hG_match)
  · by_cases hG_star : ∃ c : Fin n, ∀ u v : Fin n, G.Adj u v → u = c ∨ v = c
    · exact h1 n hn φ hφ hs G (Or.inr hG_star)
    · by_cases hGc : (∀ v u w : Fin n, Gᶜ.Adj v u → Gᶜ.Adj v w → u = w) ∨
          (∃ c : Fin n, ∀ u v : Fin n, Gᶜ.Adj u v → u = c ∨ v = c)
      · have hψ_sub : ∀ A B : SimpleGraph (Fin n), Sub A B ↔ Sub (φ Aᶜ)ᶜ (φ Bᶜ)ᶜ :=
          fun A B => (sub_compl_iff A B).trans ((hφ Bᶜ Aᶜ).trans (sub_compl_iff (φ Bᶜ) (φ Aᶜ)))
        have hψ_surj : ∀ H : SimpleGraph (Fin n),
            ∃ A : SimpleGraph (Fin n), Nonempty ((φ Aᶜ)ᶜ ≃g H) := by
          intro H
          obtain ⟨Y, hY⟩ := hs Hᶜ
          refine ⟨Yᶜ, ?_⟩
          simpa only [compl_compl] using iso_compl hY
        have hfixed := h1 n hn (fun X => (φ Xᶜ)ᶜ) hψ_sub hψ_surj Gᶜ hGc
        simpa only [compl_compl] using iso_compl hfixed
      · exact h2 n hn φ hφ hs G hG_match hG_star (not_or.mp hGc).1 (not_or.mp hGc).2

end OMA.R_mo_153208_R2
