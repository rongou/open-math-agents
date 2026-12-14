import OMAReductions.R_Erdos20_erdos_20_R1_H2_R2_H1_R1
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Alphabet relabeling: sorted letter histograms for constant-composition word sunflowers

Reduces `Erdos20.erdos_20.R1.H2.R2.H1.R1.H2` (the diagonal word `r`-sunflower bound for
constant-composition families with an arbitrary letter histogram `μ`) to histograms that are
sorted in non-increasing order (`μ 0 ≥ μ 1 ≥ ⋯`).

The key symmetry: for any permutation `σ` of the alphabet `Fin N`, the letterwise relabeling
`v ↦ σ⁻¹ ∘ v` is a bijection of `Fin N → Fin N` that
* preserves cardinalities of families,
* transports the histogram `μ` to `μ ∘ σ`,
* preserves the coordinatewise sunflower condition (a coordinate is constant, resp. injective,
  across the petals before relabeling iff it is after relabeling), hence preserves
  `r`-sunflower-freeness.

* `H1`: **Sorting permutations**: every histogram `μ : Fin N → ℕ` has a permutation `σ` of
  the alphabet with `μ ∘ σ` antitone.
* `H2`: **Sorted-histogram diagonal word sunflower bound**: the bound `V.card ≤ D ^ N` for
  `r`-sunflower-free families all of whose words share a fixed *antitone* histogram `μ`.

`main` relabels an arbitrary constant-composition family along the sorting permutation, applies
`H2`, and transfers the bound back.
-/

namespace OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1

/-- Every letter histogram can be sorted into non-increasing order by permuting the alphabet. -/
def H1 : Prop :=
  ∀ (N : ℕ) (μ : Fin N → ℕ), ∃ σ : Equiv.Perm (Fin N), Antitone (μ ∘ σ)

/-- Diagonal word `r`-sunflower bound restricted to constant-composition families whose common
letter histogram `μ` is sorted in non-increasing order. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ D : ℕ, 1 ≤ D ∧ ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∀ μ : Fin N → ℕ, Antitone μ → (∑ a : Fin N, μ a = N) →
      ∀ V : Finset (Fin N → Fin N),
        (∀ v ∈ V, ∀ a : Fin N,
          (Finset.univ.filter (fun j : Fin N => v j = a)).card = μ a) →
        (∀ w : Fin r → Fin N → Fin N, (∀ i, w i ∈ V) →
          (∀ j, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
          ∀ a b, w a = w b) → V.card ≤ D ^ N

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 r hr
  obtain ⟨D, hD, hbound⟩ := h2 r hr
  refine ⟨D, hD, fun L => ?_⟩
  obtain ⟨N, hLN, hN⟩ := hbound L
  refine ⟨N, hLN, fun μ hμ V hV hsf => ?_⟩
  obtain ⟨σ, hσ⟩ := h1 N μ
  let f : (Fin N → Fin N) ↪ (Fin N → Fin N) :=
    ⟨fun v => σ.symm ∘ v, fun v₁ v₂ h => by
      funext j
      have := congrFun h j
      simpa using this⟩
  have hf : ∀ (u : Fin N → Fin N) (j : Fin N), f u j = σ.symm (u j) := fun _ _ => rfl
  let V' : Finset (Fin N → Fin N) := V.map f
  have hsum : ∑ a : Fin N, (μ ∘ σ) a = N := by
    calc ∑ a : Fin N, (μ ∘ σ) a = ∑ a : Fin N, μ a := Equiv.sum_comp σ μ
      _ = N := hμ
  have hhist : ∀ v ∈ V', ∀ a : Fin N,
      (Finset.univ.filter (fun j : Fin N => v j = a)).card = (μ ∘ σ) a := by
    intro v hv a
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    have hset : (Finset.univ.filter (fun j : Fin N => (f u) j = a)) =
        Finset.univ.filter (fun j : Fin N => u j = σ a) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf]
      constructor
      · intro h
        rw [← h]
        simp
      · intro h
        rw [h]
        simp
    rw [hset]
    exact hV u hu (σ a)
  have hsf' : ∀ w : Fin r → Fin N → Fin N, (∀ i, w i ∈ V') →
      (∀ j, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
      ∀ a b, w a = w b := by
    intro w hw hcoord a b
    let w' : Fin r → Fin N → Fin N := fun i => σ ∘ w i
    have hw' : ∀ i, w' i ∈ V := by
      intro i
      obtain ⟨u, hu, hu'⟩ := Finset.mem_map.mp (hw i)
      have : w' i = u := by
        funext j
        have := congrFun hu' j
        rw [hf] at this
        simp [w', ← this]
      rw [this]
      exact hu
    have hcoord' : ∀ j, (∀ a b, w' a j = w' b j) ∨ Function.Injective (fun i => w' i j) := by
      intro j
      rcases hcoord j with h | h
      · left
        intro a b
        simp [w', h a b]
      · right
        intro a b hab
        apply h
        simpa [w'] using hab
    have := hsf w' hw' hcoord' a b
    funext j
    have hj := congrFun this j
    simpa [w'] using hj
  have hcard : V'.card ≤ D ^ N := hN (μ ∘ σ) hσ hsum V' hhist hsf'
  simpa [V'] using hcard

end OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1
