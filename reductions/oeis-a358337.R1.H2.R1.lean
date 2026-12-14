import OMAReductions.R_oeis_a358337_R1
import Mathlib

/-!
# Finite spiral windows

A length-K window uses its first K labels. It enforces injectivity there
and enforces a cell equation whenever all its neighbors are inside.
H1 says that, for any desired prefix length m, one sufficiently large
window K suffices to recognize exactly the globally extendible prefixes.
The radius is independent of the labels. H2 concerns only minimization
on finite windows: each integer must appear at a bounded position in
minimizers of arbitrarily large windows. Allowing its position to drift
with K would lose the assertion about the infinite limit.
-/
namespace OMA.R_oeis_a358337_R1_H2_R1
open OMA.S_oeis_a358337

private theorem priority_inj : Function.Injective priority := by
  intro x y h
  unfold priority at h
  split_ifs at h <;> omega

private theorem window_restrict {f : ℕ → ℤ} (hf : IsSumSpiral f) (K : ℕ) :
    (fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)) K f := by
  refine ⟨fun _ _ _ _ h => hf.1 h, ?_⟩
  intro i _ S hs _
  obtain ⟨T, ht, val⟩ := hf.2 i
  have e : T = S := Finset.ext (fun j => (ht j).trans (hs j).symm)
  simpa [e] using val

/-- Uniform finite lookahead for extending a prefix to an injective sum spiral. -/
def H1 : Prop :=
  let valid := fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)
  ∀ m : ℕ, ∃ K : ℕ, m ≤ K ∧
    ∀ p : ℕ → ℤ, valid K p →
      ∃ b : ℕ → ℤ, IsSumSpiral b ∧ ∀ i < m, b i = p i

/-- Tight occurrence of each integer among lexicographically least finite windows. -/
def H2 : Prop :=
  let valid := fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)
  ∀ x : ℤ, ∃ m : ℕ, ∀ L : ℕ, ∃ K : ℕ, max L m ≤ K ∧
    ∃ p : ℕ → ℤ, valid K p ∧
      (∀ q : ℕ → ℤ, valid K q → ∀ i < K,
        (∀ j < i, p j = q j) → priority (p i) ≤ priority (q i)) ∧
      ∃ i < m, p i = x

theorem main : H1 → H2 → OMA.R_oeis_a358337_R1.H2 := by
  intro extend hit a ha least x
  obtain ⟨m, hm⟩ := hit x
  obtain ⟨L, hmL, hL⟩ := extend m
  obtain ⟨K, hK, p, valid, minP, i, him, hix⟩ := hm L
  have hLK : L ≤ K := (le_max_left L m).trans hK
  have validL : (fun (K : ℕ) (p : ℕ → ℤ) =>
    (∀ i < K, ∀ j < K, p i = p j → i = j) ∧
    (∀ i < K, ∀ S : Finset ℕ,
      (∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) →
      (∀ j ∈ S, j < K) → p i = S.sum p)) L p := by
    refine ⟨fun u hu v hv e => valid.1 u (lt_of_lt_of_le hu hLK) v (lt_of_lt_of_le hv hLK) e, ?_⟩
    intro u hu S hs hin
    exact valid.2 u (lt_of_lt_of_le hu hLK) S hs (fun j hj => lt_of_lt_of_le (hin j hj) hLK)
  obtain ⟨b, hb, hbp⟩ := hL p validL
  have agree (t : ℕ) (ht : t < m) : a t = p t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have prev (j : ℕ) (hj : j < t) : a j = p j := ih j hj (by omega)
      have h₁ := least b hb t (fun j hj => (prev j hj).trans (hbp j (by omega)).symm)
      have h₂ := minP a (window_restrict ha K) t (by omega) (fun j hj => (prev j hj).symm)
      rw [hbp t ht] at h₁
      exact priority_inj (le_antisymm h₁ h₂)
  exact ⟨i, (agree i him).trans hix⟩

end OMA.R_oeis_a358337_R1_H2_R1
