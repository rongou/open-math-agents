import OMAStatements.S_mo_289486
import Mathlib

/-!
# Nullity after removing a pendant edge

Credit: @gearashi

The leaf equation forces the value at its neighbor to vanish. The neighbor's
equation then determines the value at the leaf. Restriction to the other
vertices is therefore a linear bijection between the two kernels.
-/

open Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_289486.main := by
  intro V _ _ G _ v u h
  classical
  let W := {w : V // w ≠ v ∧ w ≠ u}
  let A := G.adjMatrix ℝ
  let B := A.submatrix (fun w : W => w.val) fun w : W => w.val
  have adj (j : V) : G.Adj v j ↔ j = u := by rw [← G.mem_neighborFinset, h, mem_singleton]
  have vu : v ≠ u := fun e => G.irrefl ((adj v).2 e)
  have leaf (j : V) : A v j = if j = u then 1 else 0 := by simp [A, SimpleGraph.adjMatrix_apply, adj]
  have sum (f : V → ℝ) : ∑ j, f j = f v + f u + ∑ j : W, f j.val := by
    have a := sum_erase_add univ f (mem_univ v)
    have b := sum_erase_add (univ.erase v) f (mem_erase.mpr ⟨vu.symm, mem_univ u⟩)
    rw [← sum_subtype ((univ.erase v).erase u) (p := fun j => j ≠ v ∧ j ≠ u)
      (by intro j; simp [and_comm]) f]
    linarith
  have atLeaf (x : V → ℝ) : (A *ᵥ x) v = x u := by
    simp [mulVec, dotProduct, leaf, ite_mul]
  have row (x : V → ℝ) (i : V) : (A *ᵥ x) i = (if i = u then x v else 0) +
      A i u * x u + ∑ j : W, A i j * x j := by
    change (∑ j, A i j * x j) = _
    rw [sum, show A i v = A v i from (G.isSymm_adjMatrix (α := ℝ)).apply _ _, leaf, ite_mul]
    simp
  have criterion (x : V → ℝ) : x ∈ LinearMap.ker A.toLin' ↔ x u = 0 ∧
      x v = -∑ j : W, A u j * x j ∧ (fun j : W => x j) ∈ LinearMap.ker B.toLin' := by
    simp only [LinearMap.mem_ker, toLin'_apply, funext_iff, Pi.zero_apply]
    constructor
    · intro hx
      have hu : x u = 0 := atLeaf x ▸ hx v
      refine ⟨hu, ?_, fun j => ?_⟩
      · simpa [row, hu, eq_neg_iff_add_eq_zero] using hx u
      · have q := hx j.val
        rw [row, if_neg j.prop.2, hu, mul_zero, zero_add, zero_add] at q
        exact q
    · rintro ⟨hu, hv, rest⟩ i
      by_cases e : i = v
      · simpa [e, atLeaf] using hu
      by_cases d : i = u
      · simp [d, row, hu, hv]
      · rw [row, if_neg d, hu, mul_zero, zero_add, zero_add]
        exact rest ⟨i,e,d⟩
  let restrict : LinearMap.ker A.toLin' →ₗ[ℝ] LinearMap.ker B.toLin' :=
    { toFun := fun x => ⟨fun j => x.val j, ((criterion _).1 x.prop).2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply (LinearEquiv.ofBijective restrict ?_).finrank_eq
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x h
    have zero (j : W) : x.val j = 0 := congrFun (congrArg Subtype.val h) j
    obtain ⟨hu,hv,_⟩ := (criterion _).1 x.prop
    apply Subtype.ext
    funext i
    by_cases e : i = v
    · simp [e,hv,zero]
    by_cases d : i = u
    · simpa [d] using hu
    · exact zero ⟨i,e,d⟩
  · intro y
    let x (i : V) := if h : i ≠ v ∧ i ≠ u then y.val ⟨i,h⟩
      else if i = u then 0 else -∑ j : W, A u j * y.val j
    have rest (j : W) : x j = y.val j := by simp [x, j.prop]
    refine ⟨⟨x, (criterion _).2 ⟨by simp [x], by simp [x,vu,rest], ?_⟩⟩, ?_⟩
    · simpa only [rest] using y.prop
    · exact Subtype.ext (funext rest)
