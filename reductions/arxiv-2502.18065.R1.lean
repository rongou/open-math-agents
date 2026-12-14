import OMAStatements.S_arxiv_2502_18065

/-!
# Reduction of arXiv:2502.18065 (Bounded Flip-Width and Bounded Merge-Width)

Credit: @bigdegenenergy

We decompose Conjecture 1.17 of Dreier and Toruńczyk (*Merge-width and
First-Order Model Checking*, https://arxiv.org/abs/2502.18065) into two
independent, graph- and profile-level implications eliminating arbitrary
graph-class predicates:

- `H1` (provable direction, §7.3 of Dreier–Toruńczyk): every finite graph
  with radius-`2 * r` merge-width at most `k` has radius-`r` flip-width at
  most `k + 2 ^ k`.
- `H2` (open converse direction): for every flip-width bounding profile
  `f : ℕ → ℕ` and radius `r : ℕ`, there is a uniform bound `k : ℕ` on the
  radius-`r` merge-width of all finite graphs whose radius-`s` flip-width is
  at most `f s` for every `s : ℕ`.
-/

namespace OMA.R_arxiv_2502_18065_R1

/-- Quantitative single-graph implication from merge-width to flip-width
(Dreier–Toruńczyk, §7.3): radius-`2 * r` merge-width at most `k` implies
radius-`r` flip-width at most `k + 2 ^ k`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (r k : ℕ),
    OMA.S_arxiv_2502_18065.HasMergeWidth G (2 * r) k →
      OMA.S_arxiv_2502_18065.HasFlipWidth G r (k + 2 ^ k)

/-- Open uniform converse: every universal flip-width profile class
`{G | ∀ s, HasFlipWidth G s (f s)}` has bounded radius-`r` merge-width for
each radius `r`. -/
def H2 : Prop :=
  ∀ (f : ℕ → ℕ) (r : ℕ), ∃ k : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
      (∀ s : ℕ, OMA.S_arxiv_2502_18065.HasFlipWidth G s (f s)) →
        OMA.S_arxiv_2502_18065.HasMergeWidth G r k

lemma bounded_mergeWidth_of_bounded_flipWidth
    (h2 : H2)
    (C : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop)
    (hFW : ∀ r : ℕ, ∃ k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
      C n G → OMA.S_arxiv_2502_18065.HasFlipWidth G r k) :
    ∀ r : ℕ, ∃ k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
      C n G → OMA.S_arxiv_2502_18065.HasMergeWidth G r k := by
  choose f hf using hFW
  intro r
  obtain ⟨k, hk⟩ := h2 f r
  exact ⟨k, fun n G hC => hk n G (fun s => hf s n G hC)⟩

lemma bounded_flipWidth_of_bounded_mergeWidth
    (h1 : H1)
    (C : (n : ℕ) → SimpleGraph (Fin (n + 1)) → Prop)
    (hMW : ∀ r : ℕ, ∃ k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
      C n G → OMA.S_arxiv_2502_18065.HasMergeWidth G r k) :
    ∀ r : ℕ, ∃ k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
      C n G → OMA.S_arxiv_2502_18065.HasFlipWidth G r k := by
  intro r
  obtain ⟨k, hk⟩ := hMW (2 * r)
  exact ⟨k + 2 ^ k, fun n G hC => h1 n G r k (hk n G hC)⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_18065.main := by
  intro h1 h2 C
  exact ⟨bounded_mergeWidth_of_bounded_flipWidth h2 C,
    bounded_flipWidth_of_bounded_mergeWidth h1 C⟩

end OMA.R_arxiv_2502_18065_R1
