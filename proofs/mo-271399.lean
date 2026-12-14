import OMAStatements.S_mo_271399

open scoped BigOperators

namespace OMA.S_mo_271399

/-- The rational sum of squares of a finitely supported vector. -/
private noncomputable def sumSquares {ι : Type*} (v : ι →₀ ℚ) : ℚ :=
  ∑ i ∈ v.support, (v i) ^ 2

private theorem sumSquares_on {ι : Type*} (v : ι →₀ ℚ) (s : Finset ι)
    (hs : v.support ⊆ s) : sumSquares v = ∑ i ∈ s, (v i) ^ 2 :=
  Finset.sum_subset hs fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]

/-- If the endpoints and midpoint have the same squared length, the endpoints coincide. -/
private theorem eq_endpoints_of_sumSquares {ι : Type*} {x y z : ι →₀ ℚ}
    (hmid : x + z = y + y) (hxy : sumSquares x = sumSquares y)
    (hzy : sumSquares z = sumSquares y) : x = z := by
  classical
  let s := x.support ∪ y.support ∪ z.support
  have hx : x.support ⊆ s := Finset.subset_union_left.trans Finset.subset_union_left
  have hy : y.support ⊆ s := Finset.subset_union_right.trans Finset.subset_union_left
  have hz : z.support ⊆ s := Finset.subset_union_right
  have hcoord (i : ι) : x i + z i = y i + y i := by
    simpa using DFunLike.congr_fun hmid i
  have hzero : ∑ i ∈ s, (x i - z i) * (x i - z i) = 0 := calc
    _ = ∑ i ∈ s, (2 * (x i) ^ 2 + 2 * (z i) ^ 2 - 4 * (y i) ^ 2) := by
      exact Finset.sum_congr rfl fun i _ => by linear_combination -(x i + z i + 2 * y i) * hcoord i
    _ = 2 * sumSquares x + 2 * sumSquares z - 4 * sumSquares y := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, ← sumSquares_on x s hx,
        ← sumSquares_on y s hy, ← sumSquares_on z s hz]
    _ = 0 := by rw [hxy, hzy]; ring
  ext i
  by_cases hi : i ∈ s
  · exact sub_eq_zero.mp ((Finset.sum_mul_self_eq_zero_iff s _).mp hzero i hi)
  · rw [Finsupp.notMem_support_iff.mp (hi ∘ (hx ·)), Finsupp.notMem_support_iff.mp (hi ∘ (hz ·))]

private theorem threeAPFree_fiber {ι : Type*} (b : Module.Basis ι ℚ ℝ)
    (A : Set ℝ) (q : ℚ) : ThreeAPFree {x ∈ A | sumSquares (b.repr x) = q} := by
  intro x hx y hy z hz hmid
  have hxz : x = z := b.repr.injective
    (eq_endpoints_of_sumSquares (by simpa using congrArg b.repr hmid)
      (hx.2.trans hy.2.symm) (hz.2.trans hy.2.symm))
  linarith

end OMA.S_mo_271399

open OMA.S_mo_271399 in
theorem OMA.solution : type_of% @OMA.S_mo_271399.main := by
  intro n hn A hA
  obtain ⟨s, ⟨b⟩⟩ := Module.Basis.exists_basis (K := ℚ) (V := ℝ)
  let B (q : ℚ) : Set ℝ := {x ∈ A | sumSquares (b.repr x) = q}
  obtain ⟨q, hq⟩ : ∃ q, ¬ IsMeagre (B q) := by
    by_contra h
    apply hA
    apply (isMeagre_iUnion fun q => not_not.mp (not_exists.mp h q)).mono
    intro x hx
    exact Set.mem_iUnion.2 ⟨_, hx, rfl⟩
  refine ⟨B q, fun _ hx => hx.1, hq, ?_⟩
  rintro ⟨a, d, hd, h⟩
  have ha : a ∈ B q := by simpa using h ⟨0, by omega⟩
  have had : a + d ∈ B q := by simpa using h ⟨1, by omega⟩
  have ha2d : a + 2 * d ∈ B q := by simpa using h ⟨2, by omega⟩
  exact hd (by linarith [threeAPFree_fiber b A q ha had ha2d (by ring)])
