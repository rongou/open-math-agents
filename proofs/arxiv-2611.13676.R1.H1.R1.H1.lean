import OMAReductions.R_arxiv_2611_13676_R1_H1_R1

/-!
# Proof of arxiv-2611.13676.R1.H1.R1.H1

A non-erasing letter-to-word map `π` has an infinite image word of the fixed point of
`substitution m`. The iterates `iterateFromZero m k` form a chain for the "is an initial segment
of" order, so their images under `flatMap π` do too. The image of the `n`-th iterate has more
than `n` letters, so the word `n ↦ (image of the n-th iterate)[n]` is well defined and agrees
with every image on its whole length.
-/

open OMA.S_arxiv_2611_13676

private lemma oma_subst_length (m i : ℕ) : 2 ≤ (substitution m i).length := by
  unfold substitution
  split_ifs <;> simp

private lemma oma_flatMap_length {m : ℕ} (l : List ℕ) :
    2 * l.length ≤ (l.flatMap (substitution m)).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := oma_subst_length m a
    omega

private lemma oma_iter_length (m : ℕ) : ∀ k : ℕ, k + 1 ≤ (iterateFromZero m k).length
  | 0 => by simp [iterateFromZero]
  | k + 1 => by
    have hk := oma_iter_length m k
    have hfm := oma_flatMap_length (m := m) (iterateFromZero m k)
    simp only [iterateFromZero]
    omega

private lemma oma_iter_chain_succ (m : ℕ) (hm : 2 ≤ m) :
    ∀ k : ℕ, iterateFromZero m k <+: iterateFromZero m (k + 1)
  | 0 => by
    simp only [iterateFromZero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      substitution, show 0 + 1 < m by omega, ↓reduceIte]
    exact ⟨[1], rfl⟩
  | k + 1 => by
    obtain ⟨t, ht⟩ := oma_iter_chain_succ m hm k
    refine ⟨t.flatMap (substitution m), ?_⟩
    conv_rhs => rw [iterateFromZero, ← ht, List.flatMap_append]
    rfl

private lemma oma_iter_chain (m : ℕ) (hm : 2 ≤ m) :
    ∀ {a b : ℕ}, a ≤ b → iterateFromZero m a <+: iterateFromZero m b := by
  intro a b hab
  induction hab with
  | refl => exact List.prefix_refl _
  | @step b _ ih => exact ih.trans (oma_iter_chain_succ m hm b)

private lemma oma_image_length {d : ℕ} (π : ℕ → List (Fin d)) (hπ : ∀ i : ℕ, π i ≠ [])
    (l : List ℕ) : l.length ≤ (l.flatMap π).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha : 0 < (π a).length := by
      rcases hx : π a with _ | ⟨x, xs⟩
      · exact absurd hx (hπ a)
      · simp
    omega

private lemma oma_image_chain {d : ℕ} (π : ℕ → List (Fin d)) (m : ℕ) (hm : 2 ≤ m) {a b : ℕ}
    (hab : a ≤ b) :
    (iterateFromZero m a).flatMap π <+: (iterateFromZero m b).flatMap π := by
  obtain ⟨t, ht⟩ := oma_iter_chain m hm hab
  refine ⟨t.flatMap π, ?_⟩
  rw [← ht, List.flatMap_append]

theorem OMA.solution : OMA.R_arxiv_2611_13676_R1_H1_R1.H1 := by
  intro d m hm π hπ
  have hlen : ∀ n : ℕ, n < ((iterateFromZero m n).flatMap π).length := by
    intro n
    have h1 := oma_iter_length m n
    have h2 := oma_image_length π hπ (iterateFromZero m n)
    omega
  refine ⟨fun n => ((iterateFromZero m n).flatMap π)[n]'(hlen n), ?_⟩
  intro k
  apply List.ext_getElem
  · simp [factor]
  · intro j h1 h2
    simp only [factor, List.getElem_ofFn, zero_add]
    have hA := oma_image_chain π m hm (le_max_right k j)
    have hB := oma_image_chain π m hm (le_max_left k j)
    have e1 := List.IsPrefix.getElem hA (hlen j)
    have e2 := List.IsPrefix.getElem hB h2
    exact e1.trans e2.symm
