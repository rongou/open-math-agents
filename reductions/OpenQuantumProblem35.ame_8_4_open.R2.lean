import FormalConjectures.OpenQuantumProblems.«35»
import Mathlib

/-! Constructing an AME state of eight four-level parties by pairing entries of a sparse array.
Source: Open Quantum Problem 35, https://openquantumproblems.com/p/E14.
The existing Weyl-moment reduction (#94328, tongenspace) tests expectations of operators.
Here the search instead chooses a support and matches columns shared by each pair of rows.
Each match contributes an integer relation with prescribed parity. For a fixed matching,
the parity prescription is consistent exactly when all integer dependencies among these
relations have even coefficient sum. This last test can be made by integer matrix reduction.
The construction is sufficient; the support multiplicity is any positive integer and the phases may be complex. -/

namespace OMA.R_OpenQuantumProblem35_ame_8_4_open_R2

open OpenQuantumProblem35
open scoped BigOperators

/-- Find a uniform support and a consistent parity character on its matched rectangles. -/
def H1 : Prop :=
  let e := fun x : Config 8 4 => Finsupp.single x (1 : ℤ)
  let atCut := fun (π : Equiv.Perm (Fin 8)) (a b : Config 4 4) =>
    permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
  ∃ (C : Finset (Config 8 4)) (k : ℕ), 0 < k ∧ C.card = 256*k ∧
    (∀ π a, (Finset.univ.filter (fun b => atCut π a b ∈ C)).card = k) ∧
    ∃ (L : AddSubgroup (Config 8 4 →₀ ℤ)) (g : L →+ ZMod 2),
      ∀ π a a', a ≠ a' → ∃ σ : Equiv.Perm (Config 4 4), ∀ b,
        let x := atCut π a b
        let y := atCut π a' b
        let u := atCut π a (σ b)
        let v := atCut π a' (σ b)
        ((x ∈ C ∧ y ∈ C) ↔ (u ∈ C ∧ v ∈ C)) ∧
        (x ∈ C → y ∈ C → ∃ h : e x - e y - e u + e v ∈ L, g ⟨_, h⟩ = 1)

/-- Realize the odd relations of any such integer lattice by antipodal unit phases. -/
def H2 : Prop :=
  let e := fun x : Config 8 4 => Finsupp.single x (1 : ℤ)
  ∀ (L : AddSubgroup (Config 8 4 →₀ ℤ)) (g : L →+ ZMod 2),
    ∃ f : Config 8 4 → ℂ, (∀ x, ‖f x‖ = 1) ∧
      ∀ x y u v (h : e x - e y - e u + e v ∈ L), g ⟨_, h⟩ = 1 →
        f x * star (f y) = -(f u * star (f v))

theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_8_4_open := by
  classical
  rintro ⟨C, k, hk, hcard, hrows, L, g, hmatch⟩ h2
  obtain ⟨f, hf, hrel⟩ := h2 L g
  let A := fun x : Config 8 4 => if x ∈ C then uniformCoeff C.card * f x else 0
  let ψ := mkStateVector A
  have hpos : 0 < C.card := by omega
  have amplitude (x : Config 8 4) :
      ‖A x‖ ^ 2 = if x ∈ C then (C.card : ℝ)⁻¹ else 0 := by
    by_cases hx : x ∈ C <;> simp [A, hx, hf, uniformCoeff_norm_sq]
  have normalized : IsNormalized ψ := by
    apply (isNormalized_iff_norm_sq_eq_one ψ).2
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ x, ‖A x‖ ^ 2) = 1
    simp_rw [amplitude]
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul, ne_of_gt hpos]
  let atCut := fun (π : Equiv.Perm (Fin 8)) (a b : Config 4 4) =>
    permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
  refine ⟨ψ, normalized, fun π => ?_⟩
  ext a a'
  change (∑ b : Config 4 4, A (atCut π a b) * star (A (atCut π a' b))) = _
  rw [maximallyMixed_apply]
  by_cases same : a = a'
  · subst a'
    rw [if_pos rfl]
    have diag (x : Config 8 4) :
        A x * star (A x) = if x ∈ C then (C.card : ℂ)⁻¹ else 0 := by
      rw [show A x * star (A x) = (‖A x‖ ^ 2 : ℝ) by
        simpa [RCLike.star_def] using (RCLike.mul_conj (A x))]
      rw [amplitude]
      split_ifs <;> simp
    simp_rw [diag]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    change ((Finset.univ.filter (fun b => atCut π a b ∈ C)).card : ℂ) * _ = _
    rw [hrows π a, hcard]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
    norm_num [card_config, mul_inv_rev, hk', mul_comm, mul_assoc, mul_left_comm]
  · rw [if_neg same]
    obtain ⟨σ, hσ⟩ := hmatch π a a' same
    let t := fun b : Config 4 4 => A (atCut π a b) * star (A (atCut π a' b))
    have opposite (b : Config 4 4) : t b = -t (σ b) := by
      obtain ⟨hmem, hrect⟩ := hσ b
      change (atCut π a b ∈ C ∧ atCut π a' b ∈ C ↔
        atCut π a (σ b) ∈ C ∧ atCut π a' (σ b) ∈ C) at hmem
      by_cases both : atCut π a b ∈ C ∧ atCut π a' b ∈ C
      · obtain ⟨h, oddRel⟩ := hrect both.1 both.2
        have hr := hrel _ _ _ _ h oddRel
        change f (atCut π a b) * star (f (atCut π a' b)) =
          -(f (atCut π a (σ b)) * star (f (atCut π a' (σ b)))) at hr
        obtain ⟨hu, hv⟩ := hmem.mp both
        simp only [t, A, if_pos both.1, if_pos both.2, if_pos hu, if_pos hv, star_mul]
        linear_combination uniformCoeff C.card * star (uniformCoeff C.card) * hr
      · have nextBoth := fun h => both (hmem.mpr h)
        have zero (b : Config 4 4) (hb : ¬ (atCut π a b ∈ C ∧ atCut π a' b ∈ C)) :
            t b = 0 := by
          by_cases hx : atCut π a b ∈ C
          · have hy : atCut π a' b ∉ C := fun h => hb ⟨hx, h⟩
            simp [t, A, hy]
          · simp [t, A, hx]
        simp [zero b both, zero (σ b) nextBoth]
    change (∑ b, t b) = 0
    have equalNeg : (∑ b, t b) = -(∑ b, t b) := calc
      _ = ∑ b, -t (σ b) := Finset.sum_congr rfl fun b _ => opposite b
      _ = _ := by rw [Finset.sum_neg_distrib, Equiv.sum_comp σ t]
    linear_combination equalNeg / 2

end OMA.R_OpenQuantumProblem35_ame_8_4_open_R2
