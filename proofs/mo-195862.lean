import OMAStatements.S_mo_195862

/- Crux. For every A B : YoungDiagram, the following equality holds in LaurentPolynomial ℤ.
  (∑ s ∈ A.cells, T (-(leg B s + arm A s + 1))) +
    (∑ s ∈ B.cells, T (leg A s + arm B s + 1)) =
  ch A.transpose + ch B + ch A.transpose * ch B * (T 1 + T (-1) - 2).
The column lengths telescope into corrections indexed by pairs of rows.
The two corrections for a row pair combine to the four boundary terms
obtained by multiplying the two row sums by (1 - T (-1)) * (T 1 - 1).
-/

open LaurentPolynomial Finset YoungDiagram OMA.S_mo_195862

namespace HookSums

private theorem byRows (A : YoungDiagram) (f : ℕ × ℕ → LaurentPolynomial ℤ) :
    (∑ s ∈ A.cells, f s) =
      ∑ i ∈ range (A.colLen 0), ∑ j ∈ range (A.rowLen i), f (i, j) := by
  have h : ∀ s ∈ A.cells, s.1 ∈ range (A.colLen 0) := by
    rintro ⟨i, j⟩ hs
    exact mem_range.mpr (lt_of_lt_of_le (mem_iff_lt_colLen.mp ((mem_cells _).mp hs))
      (A.colLen_anti 0 j (Nat.zero_le j)))
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) h f]
  refine sum_congr rfl fun i _ => ?_
  change (∑ s ∈ A.row i, f s) = _
  rw [row_eq_prod, sum_product, sum_singleton]

-- The columns shared by two rows form an initial segment of length min n t.
private theorem changeOrder (B : YoungDiagram) (n : ℕ)
    (g : ℕ → ℕ → LaurentPolynomial ℤ) :
    (∑ j ∈ range n, ∑ l ∈ range (B.colLen j), g j l) =
      ∑ l ∈ range (B.colLen 0), ∑ j ∈ range (min n (B.rowLen l)), g j l := by
  have h (j : ℕ) : (∑ l ∈ range (B.colLen j), g j l) =
      ∑ l ∈ range (B.colLen 0), if j < B.rowLen l then g j l else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [mem_filter, mem_range, ← mem_iff_lt_rowLen, mem_iff_lt_colLen]
    exact ⟨fun hl => ⟨lt_of_lt_of_le hl (B.colLen_anti 0 j (Nat.zero_le j)), hl⟩, And.right⟩
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter, mem_range, lt_min_iff]

private noncomputable def correction (f : ℤ → LaurentPolynomial ℤ) (i l n t : ℕ) :=
  f ((i : ℤ) - l - n) - f ((i : ℤ) - l - n + (min n t : ℕ))

-- At column j, telescope in l from 0 to the full height of column j in B.
-- After exchanging the sums, telescope in j over each shared segment.
private theorem expandRow (B : YoungDiagram) (f : ℤ → LaurentPolynomial ℤ) (i n : ℕ) :
    (∑ j ∈ range n, f ((i : ℤ) + j + 1 - n - B.colLen j)) =
    (∑ j ∈ range n, f ((i : ℤ) - j)) +
      ∑ l ∈ range (B.colLen 0), correction f i l n (B.rowLen l) := by
  let g := fun (j l : ℕ) =>
    f ((i : ℤ) - l - n + j) - f ((i : ℤ) - l - n + (↑(j + 1) : ℤ))
  have split (j : ℕ) : f ((i : ℤ) + j + 1 - n - B.colLen j) =
      f ((i : ℤ) + j + 1 - n) + ∑ l ∈ range (B.colLen j), g j l := by
    let u := fun l : ℕ => f ((i : ℤ) + j + 1 - n - l)
    have he (l : ℕ) : g j l = u (l + 1) - u l := by
      dsimp [g, u]
      congr 2 <;> omega
    simp_rw [he]
    rw [sum_range_sub]
    simp [u]
  simp_rw [split]
  rw [sum_add_distrib, changeOrder B n g]
  congr 1
  · rw [← sum_range_reflect (fun j : ℕ => f ((i : ℤ) - j)) n]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    congr 1
    omega
  · refine sum_congr rfl fun l _ => ?_
    simpa [g, correction] using
      (sum_range_sub' (fun j : ℕ => f ((i : ℤ) - l - n + j)) (min n (B.rowLen l)))

private theorem expandHooks (A B : YoungDiagram) (f : ℤ → LaurentPolynomial ℤ) :
    (∑ s ∈ A.cells, f (-(leg B s + arm A s + 1))) =
    (∑ s ∈ A.cells, f ((s.1 : ℤ) - s.2)) +
      ∑ i ∈ range (A.colLen 0), ∑ l ∈ range (B.colLen 0),
        correction f i l (A.rowLen i) (B.rowLen l) := by
  rw [byRows, byRows, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← expandRow B f i (A.rowLen i)]
  refine sum_congr rfl fun j _ => ?_
  dsimp [leg, arm]
  congr 1
  omega

private theorem rowLeft (i n : ℕ) :
    (∑ j ∈ range n, (T ((i : ℤ) - j) : LaurentPolynomial ℤ)) * (1 - T (-1)) =
      T (i : ℤ) - T ((i : ℤ) - n) := by
  rw [sum_mul]
  have h (j : ℕ) : (T ((i : ℤ) - j) : LaurentPolynomial ℤ) * (1 - T (-1)) =
      T ((i : ℤ) - j) - T ((i : ℤ) - (↑(j + 1) : ℤ)) := by
    rw [mul_sub, mul_one, ← T_add]
    congr 2
    omega
  simp_rw [h]
  simpa using (sum_range_sub' (fun j : ℕ => (T ((i : ℤ) - j) : LaurentPolynomial ℤ)) n)

private theorem rowRight (l t : ℕ) :
    (∑ j ∈ range t, (T ((j : ℤ) - l) : LaurentPolynomial ℤ)) * (T 1 - 1) =
      T ((t : ℤ) - l) - T (-(l : ℤ)) := by
  rw [sum_mul]
  have h (j : ℕ) : (T ((j : ℤ) - l) : LaurentPolynomial ℤ) * (T 1 - 1) =
      T ((↑(j + 1) : ℤ) - l) - T ((j : ℤ) - l) := by
    rw [mul_sub, mul_one, ← T_add]
    congr 2
    omega
  simp_rw [h]
  simpa using (sum_range_sub (fun j : ℕ => (T ((j : ℤ) - l) : LaurentPolynomial ℤ)) t)

private theorem factor :
    (T 1 + T (-1) - 2 : LaurentPolynomial ℤ) = (1 - T (-1)) * (T 1 - 1) := by
  have h : (T (-1) * T 1 : LaurentPolynomial ℤ) = 1 := by
    rw [← T_add, show (-1 : ℤ) + 1 = 0 by decide, T_zero]
  rw [sub_mul, one_mul, mul_sub, h, mul_one]
  ring

-- The shorter row determines the order of the two subtracted monomials.
private theorem rowPair (i l n t : ℕ) :
    correction T i l n t + correction (fun x => T (-x)) l i t n =
      ((∑ j ∈ range n, T ((i : ℤ) - j)) * (∑ j ∈ range t, T ((j : ℤ) - l))) *
        (T 1 + T (-1) - 2) := by
  rw [factor, mul_mul_mul_comm, rowLeft, rowRight, sub_mul, mul_sub, mul_sub]
  simp only [← T_add, correction]
  rcases le_total n t with h | h
  · rw [min_eq_left h, min_eq_right h]
    ring_nf
  · rw [min_eq_right h, min_eq_left h]
    ring_nf

private theorem flipCh (A : YoungDiagram) :
    ch A.transpose = ∑ s ∈ A.cells, T ((s.1 : ℤ) - s.2) := by
  unfold ch
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact (mem_cells _).mpr (mem_transpose.mp ((mem_cells _).mp hs))
  · intro s hs
    simpa only [mem_cells, mem_transpose, Prod.swap_swap] using hs
  · intro s _
    exact Prod.swap_swap s
  · intro s _
    exact Prod.swap_swap s
  · intro s _
    rfl

private theorem hooks (A B : YoungDiagram) :
    (∑ s ∈ A.cells, T (-(leg B s + arm A s + 1))) +
      (∑ s ∈ B.cells, T (leg A s + arm B s + 1)) =
    ch A.transpose + ch B + ch A.transpose * ch B * (T 1 + T (-1) - 2) := by
  have hb := expandHooks B A (fun z => T (-z))
  simp only [neg_neg, neg_sub] at hb
  rw [expandHooks A B T, hb, flipCh]
  unfold ch
  rw [add_add_add_comm]
  congr 1
  rw [sum_comm (s := range (B.colLen 0)), ← sum_add_distrib, byRows, byRows]
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, mul_sum, sum_mul]
  exact sum_congr rfl fun l _ => rowPair i l (A.rowLen i) (B.rowLen l)

private theorem coeffSum {α : Type} (S : Finset α) (g : α → ℤ) (k : ℤ) :
    (∑ i ∈ S, (T (g i) : LaurentPolynomial ℤ)).coeff k =
      ((S.filter fun i => g i = k).card : ℤ) := by
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, sum_boole]

private theorem groupFactors {α : Type} (S : Finset α) (g : α → ℤ)
    (f : ℤ → ℝ) (U : Finset ℤ) (h : ∀ i ∈ S, g i ∈ U) :
    (∏ i ∈ S, (f (g i))⁻¹) =
      ∏ k ∈ U, (f k)⁻¹ ^ (S.filter fun i => g i = k).card := by
  rw [← prod_fiberwise_of_maps_to (g := g) h (fun i => (f (g i))⁻¹)]
  refine prod_congr rfl fun k _ => ?_
  rw [← prod_const]
  refine prod_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

-- The multiplicities are natural numbers. Combining them before taking
-- inverses makes the identity valid even at zeros of f.
private theorem collected {α β : Type} (S : Finset α) (P : Finset β)
    (g : α → ℤ) (p : β → ℤ) (f : ℤ → ℝ) :
    (∏ i ∈ S, (f (g i))⁻¹) * (∏ j ∈ P, (f (p j))⁻¹) =
      ∏ᶠ k : ℤ, f k ^ (-(((∑ i ∈ S, T (g i)) +
        (∑ j ∈ P, T (p j)) : LaurentPolynomial ℤ).coeff k)) := by
  let U := S.image g ∪ P.image p
  have hs : ∀ i ∈ S, g i ∈ U := fun i hi => mem_union_left _ (mem_image_of_mem _ hi)
  have hp : ∀ j ∈ P, p j ∈ U := fun j hj => mem_union_right _ (mem_image_of_mem _ hj)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeffSum]
  rw [groupFactors S g f U hs, groupFactors P p f U hp, ← prod_mul_distrib]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := U)]
  · refine prod_congr rfl fun k _ => ?_
    rw [← Nat.cast_add, zpow_neg, zpow_natCast, ← inv_pow, pow_add]
  · intro k hk
    by_contra hn
    have es : (S.filter fun i => g i = k) = ∅ := by
      refine filter_eq_empty_iff.mpr fun i hi e => ?_
      exact hn (e ▸ hs i hi)
    have ep : (P.filter fun j => p j = k) = ∅ := by
      refine filter_eq_empty_iff.mpr fun j hj e => ?_
      exact hn (e ▸ hp j hj)
    exact hk (by simp [es, ep])

end HookSums

theorem OMA.solution : type_of% @OMA.S_mo_195862.main := by
  intro A B b
  have h := HookSums.collected A.cells B.cells
    (fun s => -(leg B s + arm A s + 1)) (fun s => leg A s + arm B s + 1)
    (fun k => 1 + b * (k : ℝ))
  rw [HookSums.hooks] at h
  simpa only [Ck, Int.cast_neg, mul_neg, ← sub_eq_add_neg] using h
