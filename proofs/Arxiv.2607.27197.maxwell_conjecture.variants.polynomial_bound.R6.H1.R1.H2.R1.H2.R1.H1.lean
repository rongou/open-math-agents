import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R6.H1.R1.H2.R1.H2.R1.H1:
-- terms with the same (center, offset) pair are merged by summing their coefficients.
-- Credit: @NickLeko (claude-code, model unknown)
-- The distinct pairs are the image of j ↦ (p j, b j), enumerated by Finset.equivFin; each
-- merged coefficient is the sum of c over a fiber, and the sum splits fiberwise.

namespace MaxwellH1

open scoped BigOperators

theorem combine {α : Type*} [DecidableEq α] (n : ℕ) (c : Fin n → ℝ) (q : Fin n → α) (K : α → ℝ → ℝ) :
    ∃ (m : ℕ) (c' : Fin m → ℝ) (q' : Fin m → α), m ≤ n ∧ (∀ j, ∃ i, q' j = q i) ∧
      Function.Injective q' ∧ ∀ s, ∑ j, c j * K (q j) s = ∑ j, c' j * K (q' j) s := by
  classical
  set S := Finset.univ.image q with hS
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, fun j => ∑ i ∈ Finset.univ.filter (fun i => q i = (e j).1), c i, fun j => (e j).1,
    ?_, ?_, ?_, ?_⟩
  · simpa using Finset.card_image_le (s := Finset.univ) (f := q)
  · intro j
    have : ((e j) : α) ∈ Finset.univ.image q := (e j).2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 this
    exact ⟨i, hi.symm⟩
  · intro j k h
    exact e.injective (Subtype.ext h)
  · intro s
    have h1 : ∑ j, c j * K (q j) s = ∑ x ∈ S, ∑ i ∈ Finset.univ.filter (fun i => q i = x), c i * K (q i) s :=
      (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem q (Finset.mem_univ i)) _).symm
    rw [h1]
    have h2 : ∀ x ∈ S, ∑ i ∈ Finset.univ.filter (fun i => q i = x), c i * K (q i) s =
        (∑ i ∈ Finset.univ.filter (fun i => q i = x), c i) * K x s := by
      intro x _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_coe_sort S]
    exact (Equiv.sum_comp e (fun x : S => (∑ i ∈ Finset.univ.filter (fun i => q i = x.1), c i) * K x.1 s)).symm

theorem H1 : ∀ (n : ℕ) (c p b : Fin n → ℝ), (∀ j, 0 < b j) →
    ∃ (m : ℕ) (c' p' b' : Fin m → ℝ),
      m ≤ n ∧ (∀ j, 0 < b' j) ∧ Function.Injective (fun j => (p' j, b' j)) ∧
      ∀ s : ℝ,
        (∑ j, c j * (s - p j) / (Real.sqrt ((s - p j) ^ 2 + b j)) ^ 3) =
          ∑ j, c' j * (s - p' j) / (Real.sqrt ((s - p' j) ^ 2 + b' j)) ^ 3 := by
  intro n c p b hb
  obtain ⟨m, c', q', hm, hq, hinj, hs⟩ := combine n c (fun j => (p j, b j))
    (fun x s => (s - x.1) / (Real.sqrt ((s - x.1) ^ 2 + x.2)) ^ 3)
  refine ⟨m, c', fun j => (q' j).1, fun j => (q' j).2, hm, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := hq j
    show 0 < (q' j).2
    rw [hi]; exact hb i
  · intro j k h
    exact hinj (by simpa using h)
  · intro s
    have := hs s
    simp only [mul_div_assoc] at this ⊢
    exact this

end MaxwellH1

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1.H1 :=
  MaxwellH1.H1
