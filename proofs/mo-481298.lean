import OMAStatements.S_mo_481298

namespace OMA.P_mo_481298

open OMA.S_mo_481298

section Helpers

/-! ### Section 1: Partition and Young Diagram Geometry -/

private lemma list_take_sum_mono (l : List ℕ) {i j : ℕ} (h : i ≤ j) :
    (l.take i).sum ≤ (l.take j).sum := by
  induction l generalizing i j with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.take_succ_cons, List.sum_cons]
        exact Nat.add_le_add_left (ih (by omega)) a

private lemma list_take_succ_sum (l : List ℕ) {r : ℕ} (hr : r < l.length) :
    (l.take (r + 1)).sum = (l.take r).sum + l[r] := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a t ih =>
    cases r with
    | zero => simp
    | succ r' =>
      simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih (by simp at hr; omega)]
      omega

private lemma list_take_ge_sum (l : List ℕ) {k : ℕ} (hk : l.length ≤ k) :
    (l.take k).sum = l.sum := by
  rw [List.take_of_length_le hk]

private lemma partition_parts_anti {n : ℕ} (lam : Partition n) {r₁ r₂ : ℕ}
    (h₁ : r₁ < lam.parts.length) (h₂ : r₂ < lam.parts.length) (hle : r₁ ≤ r₂) :
    lam.parts[r₂] ≤ lam.parts[r₁] := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp lam.sorted r₁ r₂ h₁ h₂ hlt

private lemma find?_rowOf_isSome {n : ℕ} (lam : Partition n) (b : Fin n) :
    ((List.range lam.parts.length).find?
      (fun r => decide (b.val < (lam.parts.take (r + 1)).sum))).isSome = true := by
  rw [List.find?_isSome]
  have hlen : 0 < lam.parts.length := by
    by_contra h
    have h0 : lam.parts = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hn : n = 0 := by rw [← lam.sum_eq, h0]; rfl
    have := b.isLt; omega
  refine ⟨lam.parts.length - 1, List.mem_range.mpr (by omega), ?_⟩
  simp only [decide_eq_true_eq]
  have hge : lam.parts.length ≤ lam.parts.length - 1 + 1 := by omega
  rw [list_take_ge_sum lam.parts hge, lam.sum_eq]
  exact b.isLt

private lemma rowOf_spec {n : ℕ} (lam : Partition n) (b : Fin n) :
    rowOf lam b < lam.parts.length ∧
    (lam.parts.take (rowOf lam b)).sum ≤ b.val ∧
    b.val < (lam.parts.take (rowOf lam b + 1)).sum := by
  unfold rowOf
  have hsome := find?_rowOf_isSome lam b
  rcases Option.isSome_iff_exists.mp hsome with ⟨r, hr⟩
  rw [hr, Option.getD_some]
  have hmem := List.mem_of_find?_eq_some hr
  rw [List.mem_range] at hmem
  have hlt : b.val < (lam.parts.take (r + 1)).sum := by
    have := List.find?_some hr
    simpa using this
  have hge : (lam.parts.take r).sum ≤ b.val := by
    cases r with
    | zero => simp
    | succ r' =>
      by_contra hlt'
      push Not at hlt'
      have hnot := List.find?_eq_some_iff_getElem.mp hr
      rcases hnot with ⟨_, i, hi, hri, hmin⟩
      have hival : i = r' + 1 := by
        rw [List.getElem_range] at hri
        exact hri
      have hbad := hmin r' (by omega)
      rw [List.getElem_range] at hbad
      simp [hlt'] at hbad
  exact ⟨hmem, hge, hlt⟩

private lemma rowOf_lt {n : ℕ} (lam : Partition n) (b : Fin n) :
    rowOf lam b < lam.parts.length := (rowOf_spec lam b).1

private lemma rowOf_sum_le {n : ℕ} (lam : Partition n) (b : Fin n) :
    (lam.parts.take (rowOf lam b)).sum ≤ b.val := (rowOf_spec lam b).2.1

private lemma rowOf_lt_sum_succ {n : ℕ} (lam : Partition n) (b : Fin n) :
    b.val < (lam.parts.take (rowOf lam b + 1)).sum := (rowOf_spec lam b).2.2

private lemma colOf_lt {n : ℕ} (lam : Partition n) (b : Fin n) :
    colOf lam b < lam.parts[rowOf lam b]'(rowOf_lt lam b) := by
  unfold colOf
  have h1 := rowOf_sum_le lam b
  have h2 := rowOf_lt_sum_succ lam b
  rw [list_take_succ_sum lam.parts (rowOf_lt lam b)] at h2
  omega

private lemma rowOf_eq_iff {n : ℕ} (lam : Partition n) (b : Fin n) {r : ℕ}
    (hr : r < lam.parts.length) :
    rowOf lam b = r ↔
      (lam.parts.take r).sum ≤ b.val ∧ b.val < (lam.parts.take (r + 1)).sum := by
  constructor
  · rintro rfl
    exact ⟨rowOf_sum_le lam b, rowOf_lt_sum_succ lam b⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := list_take_sum_mono lam.parts (show rowOf lam b + 1 ≤ r by omega)
      have := rowOf_lt_sum_succ lam b
      omega
    · have := list_take_sum_mono lam.parts (show r + 1 ≤ rowOf lam b by omega)
      have := rowOf_sum_le lam b
      omega

private lemma box_val_eq {n : ℕ} (lam : Partition n) (b : Fin n) :
    b.val = (lam.parts.take (rowOf lam b)).sum + colOf lam b := by
  unfold colOf
  have := rowOf_sum_le lam b
  omega

private lemma box_eq_iff {n : ℕ} (lam : Partition n) (b₁ b₂ : Fin n) :
    b₁ = b₂ ↔ rowOf lam b₁ = rowOf lam b₂ ∧ colOf lam b₁ = colOf lam b₂ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hr, hc⟩
    ext
    rw [box_val_eq lam b₁, box_val_eq lam b₂, hr, hc]

private lemma box_exists {n : ℕ} (lam : Partition n) {r c : ℕ}
    (hr : r < lam.parts.length) (hc : c < lam.parts[r]) :
    ∃ b : Fin n, rowOf lam b = r ∧ colOf lam b = c := by
  have hsum := lam.sum_eq
  have h1 : (lam.parts.take r).sum + c < (lam.parts.take (r + 1)).sum := by
    rw [list_take_succ_sum lam.parts hr]; omega
  have h2 : (lam.parts.take (r + 1)).sum ≤ lam.parts.sum := by
    rw [← list_take_ge_sum lam.parts (le_refl _)]
    exact list_take_sum_mono lam.parts (by omega)
  have hlt : (lam.parts.take r).sum + c < n := by omega
  let b : Fin n := ⟨(lam.parts.take r).sum + c, hlt⟩
  have hrow : rowOf lam b = r := by
    rw [rowOf_eq_iff lam b hr]
    exact ⟨Nat.le_add_right _ _, h1⟩
  refine ⟨b, hrow, ?_⟩
  unfold colOf
  rw [hrow]
  exact Nat.add_sub_cancel_left _ _

private lemma rowOf_lt_iff_val_lt {n : ℕ} (lam : Partition n) (b : Fin n) (k : ℕ) :
    rowOf lam b < k ↔ b.val < (lam.parts.take k).sum := by
  constructor
  · intro hlt
    have h1 := rowOf_lt_sum_succ lam b
    have h2 := list_take_sum_mono lam.parts (show rowOf lam b + 1 ≤ k by omega)
    omega
  · intro hlt
    by_contra hge
    push Not at hge
    have h1 := list_take_sum_mono lam.parts hge
    have h2 := rowOf_sum_le lam b
    omega

private lemma rows_lt_card {n : ℕ} (lam : Partition n) (k : ℕ) :
    (Finset.univ.filter (fun b : Fin n => rowOf lam b < k)).card = (lam.parts.take k).sum := by
  have hle : (lam.parts.take k).sum ≤ n := by
    have hsum := lam.sum_eq
    have h1 : (lam.parts.take k).sum ≤ lam.parts.sum := by
      by_cases hk : k ≤ lam.parts.length
      · rw [← list_take_ge_sum lam.parts (le_refl _)]
        exact list_take_sum_mono lam.parts hk
      · rw [list_take_ge_sum lam.parts (by omega)]
    omega
  have heq : Finset.univ.filter (fun b : Fin n => rowOf lam b < k) =
      Finset.univ.filter (fun b : Fin n => b.val < (lam.parts.take k).sum) := by
    ext b; simp [rowOf_lt_iff_val_lt]
  rw [heq]
  trans (Finset.range (lam.parts.take k).sum).card
  · refine Finset.card_nbij (fun b => b.val) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hb.2)
    · intro a _ b _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_coe, Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩), rfl⟩
  · exact Finset.card_range _

private lemma col_box_above {n : ℕ} (lam : Partition n) (b : Fin n) {r' : ℕ}
    (hr' : r' ≤ rowOf lam b) :
    ∃ b' : Fin n, rowOf lam b' = r' ∧ colOf lam b' = colOf lam b := by
  have hrlt : r' < lam.parts.length := lt_of_le_of_lt hr' (rowOf_lt lam b)
  have hclt : colOf lam b < lam.parts[r'] :=
    lt_of_lt_of_le (colOf_lt lam b) (partition_parts_anti lam hrlt (rowOf_lt lam b) hr')
  exact box_exists lam hrlt hclt

private lemma col_rows_eq_range {n : ℕ} (lam : Partition n) (c : ℕ) :
    ∃ L : ℕ, ∀ r : ℕ, (∃ b : Fin n, colOf lam b = c ∧ rowOf lam b = r) ↔ r < L := by
  let S := (Finset.univ.filter (fun b : Fin n => colOf lam b = c)).image (rowOf lam)
  refine ⟨S.card, fun r => ?_⟩
  have hdown : ∀ x ∈ S, ∀ y < x, y ∈ S := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases col_box_above lam b (le_of_lt hy) with ⟨b', hr', hc'⟩
    exact Finset.mem_image.mpr ⟨b', by simp [hc', hb], hr'⟩
  have hS : S = Finset.range S.card := by
    by_contra hne
    have hsub : ¬ S ⊆ Finset.range S.card := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by simp))
    rcases Finset.not_subset.mp hsub with ⟨x, hxS, hxnot⟩
    rw [Finset.mem_range] at hxnot
    have hrange : Finset.range (x + 1) ⊆ S := by
      intro y hy
      rw [Finset.mem_range] at hy
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hy) with rfl | hlt
      · exact hxS
      · exact hdown x hxS y hlt
    have hcard := Finset.card_le_card hrange
    rw [Finset.card_range] at hcard
    omega
  constructor
  · rintro ⟨b, hc, rfl⟩
    have : rowOf lam b ∈ S := Finset.mem_image.mpr ⟨b, by simp [hc], rfl⟩
    rw [hS, Finset.mem_range] at this
    exact this
  · intro hr
    have : r ∈ S := by rw [hS, Finset.mem_range]; exact hr
    rcases Finset.mem_image.mp this with ⟨b, hb, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨b, hb, rfl⟩

private lemma col_card_lt_eq_min {n : ℕ} (lam : Partition n) (c k : ℕ) :
    (Finset.univ.filter (fun b : Fin n => colOf lam b = c ∧ rowOf lam b < k)).card =
    min k (Finset.univ.filter (fun b : Fin n => colOf lam b = c)).card := by
  rcases col_rows_eq_range lam c with ⟨L, hL⟩
  have h1 : (Finset.univ.filter (fun b : Fin n => colOf lam b = c)).card = L := by
    trans (Finset.range L).card
    · refine Finset.card_nbij (rowOf lam) ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_coe, Finset.mem_filter] at hb
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr ((hL _).mp ⟨b, hb.2, rfl⟩))
      · intro b₁ hb₁ b₂ hb₂ h
        rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
        exact (box_eq_iff lam b₁ b₂).mpr ⟨h, hb₁.2.trans hb₂.2.symm⟩
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_range] at hr
        rcases (hL r).mpr hr with ⟨b, hc, hrb⟩
        exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩), hrb⟩
    · exact Finset.card_range L
  rw [h1]
  trans (Finset.range (min k L)).card
  · refine Finset.card_nbij (rowOf lam) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_min hb.2.2 ((hL _).mp ⟨b, hb.2.1, rfl⟩)))
    · intro b₁ hb₁ b₂ hb₂ h
      rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
      exact (box_eq_iff lam b₁ b₂).mpr ⟨h, hb₁.2.1.trans hb₂.2.1.symm⟩
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_range] at hr
      rcases (hL r).mpr (lt_of_lt_of_le hr (min_le_right k L)) with ⟨b, hc, hrb⟩
      exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hc, hrb.symm ▸ lt_of_lt_of_le hr (min_le_left k L)⟩), hrb⟩
  · exact Finset.card_range _

private lemma colOf_lt_n {n : ℕ} (lam : Partition n) (b : Fin n) :
    colOf lam b < n := by
  have := box_val_eq lam b
  have := b.isLt
  omega

private lemma sum_min_col_card {n : ℕ} (lam : Partition n) (k : ℕ) :
    ∑ c ∈ Finset.range n,
      min k (Finset.univ.filter (fun b : Fin n => colOf lam b = c)).card =
    (lam.parts.take k).sum := by
  rw [← rows_lt_card lam k]
  have hpart : (Finset.univ.filter (fun b : Fin n => rowOf lam b < k)).card =
      ∑ c ∈ Finset.range n,
        (Finset.univ.filter (fun b : Fin n => colOf lam b = c ∧ rowOf lam b < k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      exact ⟨fun h => ⟨colOf lam b, colOf_lt_n lam b, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun b hb₁ hb₂ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        exact hne (hb₁.1.symm.trans hb₂.1)
  rw [hpart]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact (col_card_lt_eq_min lam c k).symm

/-! ### Section 2: Stabilizers, Group Algebra Identities, and Tabloid Pairing -/

private def rowStab {n : ℕ} (lam : Partition n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun w : Equiv.Perm (Fin n) => ∀ b : Fin n, rowOf lam (w b) = rowOf lam b)

private def colStab {n : ℕ} (lam : Partition n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun w : Equiv.Perm (Fin n) => ∀ b : Fin n, colOf lam (w b) = colOf lam b)

private lemma mem_rowStab {n : ℕ} (lam : Partition n) (w : Equiv.Perm (Fin n)) :
    w ∈ rowStab lam ↔ ∀ b : Fin n, rowOf lam (w b) = rowOf lam b := by
  simp [rowStab]

private lemma mem_colStab {n : ℕ} (lam : Partition n) (w : Equiv.Perm (Fin n)) :
    w ∈ colStab lam ↔ ∀ b : Fin n, colOf lam (w b) = colOf lam b := by
  simp [colStab]

private lemma one_mem_rowStab {n : ℕ} (lam : Partition n) : (1 : Equiv.Perm (Fin n)) ∈ rowStab lam := by
  simp [rowStab]

private lemma mul_mem_rowStab {n : ℕ} (lam : Partition n) {u v : Equiv.Perm (Fin n)}
    (hu : u ∈ rowStab lam) (hv : v ∈ rowStab lam) : u * v ∈ rowStab lam := by
  rw [mem_rowStab] at hu hv ⊢
  intro b; simp [hu (v b), hv b]

private lemma inv_mem_rowStab {n : ℕ} (lam : Partition n) {u : Equiv.Perm (Fin n)}
    (hu : u ∈ rowStab lam) : u⁻¹ ∈ rowStab lam := by
  rw [mem_rowStab] at hu ⊢
  intro b
  have := hu (u⁻¹ b)
  simpa using this.symm

private lemma one_mem_colStab {n : ℕ} (lam : Partition n) : (1 : Equiv.Perm (Fin n)) ∈ colStab lam := by
  simp [colStab]

private lemma mul_mem_colStab {n : ℕ} (lam : Partition n) {u v : Equiv.Perm (Fin n)}
    (hu : u ∈ colStab lam) (hv : v ∈ colStab lam) : u * v ∈ colStab lam := by
  rw [mem_colStab] at hu hv ⊢
  intro b; simp [hu (v b), hv b]

private lemma inv_mem_colStab {n : ℕ} (lam : Partition n) {u : Equiv.Perm (Fin n)}
    (hu : u ∈ colStab lam) : u⁻¹ ∈ colStab lam := by
  rw [mem_colStab] at hu ⊢
  intro b
  have := hu (u⁻¹ b)
  simpa using this.symm

private lemma rowStab_inter_colStab {n : ℕ} (lam : Partition n) {w : Equiv.Perm (Fin n)}
    (hr : w ∈ rowStab lam) (hc : w ∈ colStab lam) : w = 1 := by
  apply Equiv.ext
  intro b
  rw [mem_rowStab] at hr
  rw [mem_colStab] at hc
  exact (box_eq_iff lam (w b) b).mpr ⟨hr b, hc b⟩

private lemma coeff_single_mul {R : Type*} [CommRing R] {n : ℕ}
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) (g w : Equiv.Perm (Fin n)) :
    (a * MonoidAlgebra.single g (1 : R)).coeff w = a.coeff (w * g⁻¹) := by
  rw [MonoidAlgebra.mul_def, Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (w * g⁻¹)]
  · rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp [MonoidAlgebra.coeff_single]
  · intro x _ hne
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    have hxw : x * g ≠ w := fun h => hne (by rw [← h, mul_inv_cancel_right])
    simp [MonoidAlgebra.coeff_single, hxw]
  · intro hnot
    simp only [Finsupp.mem_support_iff, ne_eq, not_not] at hnot
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp [hnot]

private lemma coeff_mul_single_left {R : Type*} [CommRing R] {n : ℕ}
    (u : Equiv.Perm (Fin n)) (a : MonoidAlgebra R (Equiv.Perm (Fin n))) (w : Equiv.Perm (Fin n)) :
    (MonoidAlgebra.single u (1 : R) * a).coeff w = a.coeff (u⁻¹ * w) := by
  rw [MonoidAlgebra.mul_def, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (u⁻¹ * w)]
  · simp [MonoidAlgebra.coeff_single]
  · intro y _ hne
    have huy : u * y ≠ w := fun h => hne (by rw [← h, inv_mul_cancel_left])
    simp [MonoidAlgebra.coeff_single, huy]
  · intro hnot
    simp only [Finsupp.mem_support_iff, ne_eq, not_not] at hnot
    simp [hnot]

private lemma coeff_rowSymm {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (w : Equiv.Perm (Fin n)) :
    (rowSymm R lam).coeff w = if w ∈ rowStab lam then 1 else 0 := by
  unfold rowSymm
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, rowStab]
  by_cases hw : ∀ b : Fin n, rowOf lam (w b) = rowOf lam b
  · rw [Finset.sum_eq_single w]
    · simp [hw]
    · intro x _ hne; simp [hne]
    · intro hnot; exact absurd (by simp [hw]) hnot
  · rw [Finset.sum_eq_zero]
    · simp [hw]
    · intro x hx
      have hne : x ≠ w := by
        rintro rfl
        simp [hw] at hx
      simp [hne]

private lemma coeff_tabloidElem {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (t w : Equiv.Perm (Fin n)) :
    (tabloidElem R lam t).coeff w = if w * t⁻¹ ∈ rowStab lam then 1 else 0 := by
  unfold tabloidElem
  rw [coeff_single_mul, coeff_rowSymm]

private lemma mem_rowStab_mul_inv_iff {n : ℕ} (lam : Partition n) (w t : Equiv.Perm (Fin n)) :
    w * t⁻¹ ∈ rowStab lam ↔ ∀ k : Fin n, rowOf lam (w k) = rowOf lam (t k) := by
  rw [mem_rowStab]
  constructor
  · intro h k
    have := h (t k)
    simpa using this
  · intro h b
    have := h (t⁻¹ b)
    simpa using this

private lemma tabloidElem_eq_of_rowStab {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ rowStab lam) (t : Equiv.Perm (Fin n)) :
    tabloidElem R lam (π * t) = tabloidElem R lam t := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro w
  rw [coeff_tabloidElem, coeff_tabloidElem]
  have hiff : w * (π * t)⁻¹ ∈ rowStab lam ↔ w * t⁻¹ ∈ rowStab lam := by
    rw [mul_inv_rev, ← mul_assoc]
    constructor
    · intro h
      have := mul_mem_rowStab lam h hπ
      simpa [mul_assoc] using this
    · intro h
      exact mul_mem_rowStab lam h (inv_mem_rowStab lam hπ)
  exact if_congr hiff rfl rfl

private lemma polytabloid_eq_sum {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (t : Equiv.Perm (Fin n)) :
    polytabloid R lam t =
      ∑ σ ∈ colStab lam, ((Equiv.Perm.sign σ : ℤ) : R) • tabloidElem R lam (σ * t) := by
  unfold polytabloid colAntisymm tabloidElem
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show MonoidAlgebra.single σ ((Equiv.Perm.sign σ : ℤ) : R) =
      ((Equiv.Perm.sign σ : ℤ) : R) • MonoidAlgebra.single σ (1 : R) by
    apply MonoidAlgebra.ext; apply Finsupp.ext; intro x; simp [MonoidAlgebra.coeff_single]]
  rw [mul_smul_comm, smul_mul_assoc, mul_assoc, MonoidAlgebra.single_mul_single, one_mul]

private lemma polytabloid_mem_permModule {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (t : Equiv.Perm (Fin n)) : polytabloid R lam t ∈ permModule R lam := by
  rw [polytabloid_eq_sum]
  exact Submodule.sum_mem _ fun σ _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ * t, rfl⟩)

private lemma jamesSpecht_le_permModule {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n) :
    jamesSpecht R lam ≤ permModule R lam := by
  rw [jamesSpecht, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact polytabloid_mem_permModule lam t

private lemma rightMul_tabloidElem {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (t g : Equiv.Perm (Fin n)) :
    rightMul R g (tabloidElem R lam t) = tabloidElem R lam (t * g) := by
  unfold rightMul tabloidElem
  rw [mul_assoc, MonoidAlgebra.single_mul_single, one_mul]

private lemma rightMul_polytabloid {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (t g : Equiv.Perm (Fin n)) :
    rightMul R g (polytabloid R lam t) = polytabloid R lam (t * g) := by
  unfold rightMul polytabloid
  rw [mul_assoc, MonoidAlgebra.single_mul_single, one_mul]

private lemma rightMul_mem_permModule {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    {a : MonoidAlgebra R (Equiv.Perm (Fin n))} (ha : a ∈ permModule R lam) (g : Equiv.Perm (Fin n)) :
    rightMul R g a ∈ permModule R lam := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨t, rfl⟩
    rw [rightMul_tabloidElem]
    exact Submodule.subset_span ⟨t * g, rfl⟩
  | zero => simp [rightMul]
  | add x y _ _ hx hy =>
    simpa [rightMul, add_mul] using Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    simpa [rightMul, smul_mul_assoc] using Submodule.smul_mem _ r hx

private lemma rightMul_mem_jamesSpecht {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    {a : MonoidAlgebra R (Equiv.Perm (Fin n))} (ha : a ∈ jamesSpecht R lam)
    (g : Equiv.Perm (Fin n)) :
    rightMul R g a ∈ jamesSpecht R lam := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨t, rfl⟩
    rw [rightMul_polytabloid]
    exact Submodule.subset_span ⟨t * g, rfl⟩
  | zero => simp [rightMul]
  | add x y _ _ hx hy =>
    simpa [rightMul, add_mul] using Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    simpa [rightMul, smul_mul_assoc] using Submodule.smul_mem _ r hx

private lemma rightMul_mem_dominanceIdeal {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    {a : MonoidAlgebra R (Equiv.Perm (Fin n))} (ha : a ∈ dominanceIdeal R lam)
    (g : Equiv.Perm (Fin n)) :
    rightMul R g a ∈ dominanceIdeal R lam := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨μ, u, v, hdom, hne, rfl⟩
    apply Submodule.subset_span
    refine ⟨μ, u, v * g, hdom, hne, ?_⟩
    unfold rightMul
    rw [mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
  | zero => simp [rightMul]
  | add x y _ _ hx hy =>
    simpa [rightMul, add_mul] using Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    simpa [rightMul, smul_mul_assoc] using Submodule.smul_mem _ r hx

private lemma permModule_coeff_rowStab {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    {b : MonoidAlgebra R (Equiv.Perm (Fin n))} (hb : b ∈ permModule R lam)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ rowStab lam) (w : Equiv.Perm (Fin n)) :
    b.coeff (π * w) = b.coeff w := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨t, rfl⟩
    rw [coeff_tabloidElem, coeff_tabloidElem]
    have hiff : π * w * t⁻¹ ∈ rowStab lam ↔ w * t⁻¹ ∈ rowStab lam := by
      rw [mul_assoc]
      constructor
      · intro h
        have := mul_mem_rowStab lam (inv_mem_rowStab lam hπ) h
        simpa [mul_assoc] using this
      · intro h
        exact mul_mem_rowStab lam hπ h
    simp [hiff]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

/-- Every right coset of `rowStab lam` contains a unique row-standard tableau. -/
private lemma existsUnique_rowStandard {n : ℕ} (lam : Partition n) (t : Equiv.Perm (Fin n)) :
    ∃! w : Equiv.Perm (Fin n), IsRowStandard lam w ∧ w * t⁻¹ ∈ rowStab lam := by
  have hrowCard : ∀ r : ℕ, (Finset.univ.filter (fun k : Fin n => rowOf lam (t k) = r)).card =
      (Finset.univ.filter (fun b : Fin n => rowOf lam b = r)).card := by
    intro r
    refine Finset.card_nbij (fun k => t k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter] at hk
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩)
    · intro k₁ _ k₂ _ h; exact t.injective h
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      exact ⟨t.symm b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb.2]⟩), by simp⟩
  have hcolCard : ∀ b : Fin n,
      (Finset.univ.filter (fun b' : Fin n => rowOf lam b' = rowOf lam b)).card =
      lam.parts[rowOf lam b]'(rowOf_lt lam b) := by
    intro b
    trans (Finset.range (lam.parts[rowOf lam b]'(rowOf_lt lam b))).card
    · refine Finset.card_nbij (colOf lam) ?_ ?_ ?_
      · intro b' hb'
        rw [Finset.mem_coe, Finset.mem_filter] at hb'
        rw [Finset.mem_coe, Finset.mem_range]
        have hlt := colOf_lt lam b'
        have hr := hb'.2
        grind
      · intro b₁ hb₁ b₂ hb₂ h
        rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
        exact (box_eq_iff lam b₁ b₂).mpr ⟨hb₁.2.trans hb₂.2.symm, h⟩
      · intro c hc
        rw [Finset.mem_coe, Finset.mem_range] at hc
        rcases box_exists lam (rowOf_lt lam b) hc with ⟨b', hr', hc'⟩
        exact ⟨b', Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩), hc'⟩
    · exact Finset.card_range _
  have hrowCardD : ∀ r : ℕ,
      (Finset.univ.filter (fun k : Fin n => rowOf lam (t k) = r)).card = lam.parts.getD r 0 := by
    intro r
    by_cases hr : r < lam.parts.length
    · simp only [List.getD, List.getElem?_eq_getElem hr, Option.getD_some]
      have hpos : 0 < lam.parts[r] := lam.pos _ (List.getElem_mem hr)
      rcases box_exists lam hr hpos with ⟨b0, hb0, _⟩
      have h3 : lam.parts[rowOf lam b0]'(rowOf_lt lam b0) = lam.parts[r] := by simp [hb0]
      have h1 : (Finset.univ.filter (fun k : Fin n => rowOf lam (t k) = r)).card =
          (Finset.univ.filter (fun b' : Fin n => rowOf lam b' = rowOf lam b0)).card := by
        rw [hb0]; exact hrowCard r
      exact h1.trans ((hcolCard b0).trans h3)
    · simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hr), Option.getD_none]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hEq
      exact hr (hEq ▸ rowOf_lt lam (t k))
  let rowEmb (r : ℕ) : Fin (lam.parts.getD r 0) ↪o Fin n :=
    (Finset.univ.filter (fun k : Fin n => rowOf lam (t k) = r)).orderEmbOfFin (hrowCardD r)
  have hcol_ltD : ∀ b : Fin n, colOf lam b < lam.parts.getD (rowOf lam b) 0 := fun b => by
    simp only [List.getD, List.getElem?_eq_getElem (rowOf_lt lam b), Option.getD_some]; exact colOf_lt lam b
  let f : Fin n → Fin n := fun b => rowEmb (rowOf lam b) ⟨colOf lam b, hcol_ltD b⟩
  have hf_row : ∀ b : Fin n, rowOf lam (t (f b)) = rowOf lam b := by
    intro b
    have hmem : f b ∈ Finset.univ.filter (fun k : Fin n => rowOf lam (t k) = rowOf lam b) :=
      Finset.orderEmbOfFin_mem _ _ _
    simpa using hmem
  have hf_mono : ∀ b₁ b₂ : Fin n, rowOf lam b₁ = rowOf lam b₂ → colOf lam b₁ < colOf lam b₂ →
      f b₁ < f b₂ := by
    intro b₁ b₂ hrow hcol
    dsimp only [f]
    have hlt : colOf lam b₁ < lam.parts.getD (rowOf lam b₂) 0 := hrow ▸ hcol_ltD b₁
    have heq1 : rowEmb (rowOf lam b₁) ⟨colOf lam b₁, hcol_ltD b₁⟩ =
        rowEmb (rowOf lam b₂) ⟨colOf lam b₁, hlt⟩ := by
      generalize hcol_ltD b₁ = h1
      revert h1 hlt
      rw [hrow]
      intro h1 hlt; rfl
    rw [heq1]
    exact (rowEmb (rowOf lam b₂)).strictMono (Fin.mk_lt_mk.mpr hcol)
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    have hrow : rowOf lam b₁ = rowOf lam b₂ := by
      rw [← hf_row b₁, h, hf_row b₂]
    apply (box_eq_iff lam b₁ b₂).mpr
    refine ⟨hrow, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hf_mono b₁ b₂ hrow hlt) h
    · exact ne_of_gt (hf_mono b₂ b₁ hrow.symm hgt) h
  let w_inv : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let w : Equiv.Perm (Fin n) := w_inv.symm
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro b₁ b₂ hrow hcol
    exact hf_mono b₁ b₂ hrow hcol
  · rw [mem_rowStab_mul_inv_iff]
    intro k
    have := hf_row (w k)
    have hwk : f (w k) = k := w_inv.apply_symm_apply k
    rw [hwk] at this
    exact this.symm
  · intro w' ⟨hstd, hstab⟩
    rw [mem_rowStab_mul_inv_iff] at hstab
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro b
    let r := rowOf lam b
    have hr : r < lam.parts.length := rowOf_lt lam b
    let S := Finset.univ.filter (fun k : Fin n => rowOf lam (t k) = r)
    have hS : S.card = lam.parts[r] := (hrowCard r).trans (hcolCard b)
    let g' : Fin lam.parts[r] → Fin n :=
      fun i => w'.symm (Classical.choose (box_exists lam hr i.isLt))
    have hg'_mono : StrictMono g' := by
      intro i j hij
      have hi := Classical.choose_spec (box_exists lam hr i.isLt)
      have hj := Classical.choose_spec (box_exists lam hr j.isLt)
      exact hstd _ _ (hi.1.trans hj.1.symm) (by rw [hi.2, hj.2]; exact hij)
    have hg'_mem : ∀ i : Fin lam.parts[r], g' i ∈ S := by
      intro i
      have hi := Classical.choose_spec (box_exists lam hr i.isLt)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, g']
      rw [← hstab, Equiv.apply_symm_apply, hi.1]
    have huniq : g' = ⇑(S.orderEmbOfFin hS) := Finset.orderEmbOfFin_unique hS hg'_mem hg'_mono
    have hci := Classical.choose_spec (box_exists lam hr (colOf_lt lam b))
    have hbeq : Classical.choose (box_exists lam hr (colOf_lt lam b)) = b :=
      (box_eq_iff lam _ _).mpr ⟨hci.1, hci.2⟩
    have hval := congrFun huniq ⟨colOf lam b, colOf_lt lam b⟩
    change w'.symm (Classical.choose (box_exists lam hr (colOf_lt lam b))) = f b at hval
    rw [hbeq] at hval
    exact hval

private lemma tabloidPairing_add_left {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (a₁ a₂ b : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    tabloidPairing R lam (a₁ + a₂) b =
      tabloidPairing R lam a₁ b + tabloidPairing R lam a₂ b := by
  unfold tabloidPairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [add_mul]

private lemma tabloidPairing_smul_left {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (r : R) (a b : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    tabloidPairing R lam (r • a) b = r * tabloidPairing R lam a b := by
  unfold tabloidPairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [mul_assoc]

private lemma tabloidPairing_add_right {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (a b₁ b₂ : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    tabloidPairing R lam a (b₁ + b₂) =
      tabloidPairing R lam a b₁ + tabloidPairing R lam a b₂ := by
  unfold tabloidPairing
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [mul_add]

private lemma tabloidPairing_smul_right {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (r : R) (a b : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    tabloidPairing R lam a (r • b) = r * tabloidPairing R lam a b := by
  unfold tabloidPairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [mul_left_comm]

private lemma tabloidPairing_zero_left {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (b : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    tabloidPairing R lam 0 b = 0 := by
  simp [tabloidPairing]

private lemma tabloidPairing_zero_right {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (a : MonoidAlgebra R (Equiv.Perm (Fin n))) :
    tabloidPairing R lam a 0 = 0 := by
  simp [tabloidPairing]

private lemma tabloidPairing_tabloidElem {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (t : Equiv.Perm (Fin n)) {b : MonoidAlgebra R (Equiv.Perm (Fin n))} (hb : b ∈ permModule R lam) :
    tabloidPairing R lam (tabloidElem R lam t) b = b.coeff t := by
  rcases existsUnique_rowStandard lam t with ⟨w₀, ⟨hstd, hstab⟩, huniq⟩
  unfold tabloidPairing
  rw [Finset.sum_eq_single w₀]
  · rw [coeff_tabloidElem, if_pos hstab, one_mul]
    have hcoeff : b.coeff w₀ = b.coeff ((w₀ * t⁻¹) * t) := by simp
    rw [hcoeff, permModule_coeff_rowStab lam hb hstab t]
  · intro w hw hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [coeff_tabloidElem]
    have hnot : w * t⁻¹ ∉ rowStab lam := fun h => hne (huniq w ⟨hw, h⟩)
    simp [hnot]
  · intro hnot
    exact absurd (by simp [hstd]) hnot

private lemma tabloidPairing_polytabloid {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (t : Equiv.Perm (Fin n)) {b : MonoidAlgebra R (Equiv.Perm (Fin n))} (hb : b ∈ permModule R lam) :
    tabloidPairing R lam (polytabloid R lam t) b =
      ∑ σ ∈ colStab lam, ((Equiv.Perm.sign σ : ℤ) : R) * b.coeff (σ * t) := by
  rw [polytabloid_eq_sum]
  induction (colStab lam) using Finset.cons_induction with
  | empty => simp [tabloidPairing_zero_left]
  | cons σ s hσ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, tabloidPairing_add_left, tabloidPairing_smul_left,
      tabloidPairing_tabloidElem lam (σ * t) hb, ih]

private lemma tabloidPairing_rightMul {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    {a b : MonoidAlgebra R (Equiv.Perm (Fin n))}
    (ha : a ∈ permModule R lam) (hb : b ∈ permModule R lam) (g : Equiv.Perm (Fin n)) :
    tabloidPairing R lam (rightMul R g a) (rightMul R g b) = tabloidPairing R lam a b := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨t, rfl⟩
    rw [rightMul_tabloidElem,
      tabloidPairing_tabloidElem lam (t * g) (rightMul_mem_permModule lam hb g),
      tabloidPairing_tabloidElem lam t hb]
    unfold rightMul
    rw [coeff_single_mul, mul_inv_cancel_right]
  | zero => simp [rightMul, tabloidPairing_zero_left]
  | add x y _ _ hx hy =>
    simp only [rightMul, add_mul, tabloidPairing_add_left] at hx hy ⊢
    rw [hx, hy]
  | smul r x _ hx =>
    simp only [rightMul, smul_mul_assoc, tabloidPairing_smul_left] at hx ⊢
    rw [hx]

/-! ### Section 3: Dominance Pigeonhole Lemma and Orthogonality `S^λ_James ⊥ H^{▷ λ}` -/

private lemma exists_strict_take_lt {n : ℕ} {μ lam : Partition n}
    (hdom : μ.dominates lam) (hne : μ ≠ lam) :
    ∃ k : ℕ, (lam.parts.take k).sum < (μ.parts.take k).sum := by
  by_contra hall
  push Not at hall
  have heq : ∀ k : ℕ, (lam.parts.take k).sum = (μ.parts.take k).sum :=
    fun k => le_antisymm (hdom k) (hall k)
  apply hne
  cases μ with | mk mp mpos msort msum =>
  cases lam with | mk lp lpos lsort lsum =>
  congr 1
  simp only at heq
  have hlen : mp.length = lp.length := by
    by_contra hlen_ne
    rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
    · have h1 := heq mp.length
      rw [list_take_ge_sum mp (le_refl _), msum, ← lsum] at h1
      have h2 : (lp.take mp.length).sum + lp[mp.length]'hlt ≤ lp.sum := by
        rw [← list_take_succ_sum lp hlt, ← list_take_ge_sum lp (le_refl _)]
        exact list_take_sum_mono lp (by omega)
      have hpos := lpos _ (List.getElem_mem hlt)
      omega
    · have h1 := heq lp.length
      rw [list_take_ge_sum lp (le_refl _), lsum, ← msum] at h1
      have h2 : (mp.take lp.length).sum + mp[lp.length]'hgt ≤ mp.sum := by
        rw [← list_take_succ_sum mp hgt, ← list_take_ge_sum mp (le_refl _)]
        exact list_take_sum_mono mp (by omega)
      have hpos := mpos _ (List.getElem_mem hgt)
      omega
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h1 := heq i
  have h2 := heq (i + 1)
  rw [list_take_succ_sum lp hi₂, list_take_succ_sum mp hi₁] at h2
  omega

private lemma pigeonhole_dominance {n : ℕ} {μ lam : Partition n}
    (hdom : μ.dominates lam) (hne : μ ≠ lam) (u : Equiv.Perm (Fin n)) :
    ∃ b₁ b₂ : Fin n, b₁ ≠ b₂ ∧ colOf lam b₁ = colOf lam b₂ ∧
      rowOf μ (u.symm b₁) = rowOf μ (u.symm b₂) := by
  rcases exists_strict_take_lt hdom hne with ⟨k, hk⟩
  by_contra hno
  push Not at hno
  let S : Finset (Fin n) := Finset.univ.filter (fun b : Fin n => rowOf μ (u.symm b) < k)
  have hScard : S.card = (μ.parts.take k).sum := by
    rw [← rows_lt_card μ k]
    refine Finset.card_nbij (fun b => u.symm b) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩)
    · intro b₁ _ b₂ _ h; exact u.symm.injective h
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact ⟨u x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx.2]⟩), by simp⟩
  have hpart : S.card = ∑ c ∈ Finset.range n,
      (S.filter (fun b => colOf lam b = c)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext b
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hb => ⟨colOf lam b, colOf_lt_n lam b, hb, rfl⟩, fun ⟨_, _, hb, _⟩ => hb⟩
    · intro c₁ _ c₂ _ hne'
      exact Finset.disjoint_left.mpr fun b hb₁ hb₂ => by
        simp only [Finset.mem_filter] at hb₁ hb₂
        exact hne' (hb₁.2.symm.trans hb₂.2)
  have hbound : ∀ c ∈ Finset.range n,
      (S.filter (fun b => colOf lam b = c)).card ≤
      min k (Finset.univ.filter (fun b : Fin n => colOf lam b = c)).card := by
    intro c _
    apply le_min
    · have hcard : (S.filter (fun b => colOf lam b = c)).card ≤ (Finset.range k).card := by
        refine Finset.card_le_card_of_injOn (fun b => rowOf μ (u.symm b)) ?_ ?_
        · intro b hb
          rw [Finset.mem_coe, Finset.mem_filter] at hb
          have hSmem : rowOf μ (u.symm b) < k := (Finset.mem_filter.mp hb.1).2
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr hSmem)
        · intro b₁ hb₁ b₂ hb₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
          by_contra hne'
          exact hno b₁ b₂ hne' (hb₁.2.trans hb₂.2.symm) heq
      simpa using hcard
    · exact Finset.card_le_card (fun b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb.2)
  have hle : S.card ≤ (lam.parts.take k).sum := by
    rw [hpart, ← sum_min_col_card lam k]
    exact Finset.sum_le_sum hbound
  omega

private lemma sum_colStab_sign_mul_gen {R : Type*} [CommRing R] {n : ℕ}
    {μ lam : Partition n} (hdom : μ.dominates lam) (hne : μ ≠ lam)
    (u v t : Equiv.Perm (Fin n)) :
    ∑ σ ∈ colStab lam, ((Equiv.Perm.sign σ : ℤ) : R) *
      (MonoidAlgebra.single u (1 : R) * rowSymm R μ * MonoidAlgebra.single v (1 : R)).coeff
        (σ * t) = 0 := by
  rcases pigeonhole_dominance hdom hne u with ⟨b₁, b₂, hne_b, hcol, hrow⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap b₁ b₂
  have hτ_col : τ ∈ colStab lam := by
    rw [mem_colStab]
    intro b
    by_cases h1 : b = b₁
    · subst h1; simp [τ, hcol]
    · by_cases h2 : b = b₂
      · subst h2; simp [τ, hcol]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne_b
  have hτ_sq : τ * τ = 1 := Equiv.swap_mul_self b₁ b₂
  have hτ_row : u⁻¹ * τ * u ∈ rowStab μ := by
    rw [mem_rowStab]
    intro x
    by_cases h1 : u x = b₁
    · have hx : x = u.symm b₁ := by rw [← h1, Equiv.symm_apply_apply]
      subst hx
      simp [τ, hrow]
    · by_cases h2 : u x = b₂
      · have hx : x = u.symm b₂ := by rw [← h2, Equiv.symm_apply_apply]
        subst hx
        simp [τ, hrow]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hcoeff_inv : ∀ σ : Equiv.Perm (Fin n),
      (MonoidAlgebra.single u (1 : R) * rowSymm R μ * MonoidAlgebra.single v (1 : R)).coeff
        (τ * σ * t) =
      (MonoidAlgebra.single u (1 : R) * rowSymm R μ * MonoidAlgebra.single v (1 : R)).coeff
        (σ * t) := by
    intro σ
    rw [coeff_single_mul, coeff_mul_single_left, coeff_rowSymm,
      coeff_single_mul, coeff_mul_single_left, coeff_rowSymm]
    have hiff : u⁻¹ * (τ * σ * t * v⁻¹) ∈ rowStab μ ↔ u⁻¹ * (σ * t * v⁻¹) ∈ rowStab μ := by
      have hrew : u⁻¹ * (τ * σ * t * v⁻¹) = (u⁻¹ * τ * u) * (u⁻¹ * (σ * t * v⁻¹)) := by
        simp [mul_assoc]
      rw [hrew]
      constructor
      · intro h
        have := mul_mem_rowStab μ (inv_mem_rowStab μ hτ_row) h
        simpa [mul_assoc] using this
      · intro h
        exact mul_mem_rowStab μ hτ_row h
    simp [hiff]
  let evens := (colStab lam).filter (fun σ => Equiv.Perm.sign σ = 1)
  let odds := (colStab lam).filter (fun σ => Equiv.Perm.sign σ = -1)
  have hdisj : Disjoint evens odds := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [evens, odds, Finset.mem_filter] at h1 h2
    have : (1 : ℤˣ) = -1 := h1.2.symm.trans h2.2
    exact absurd this (by decide)
  have hunion : colStab lam = evens ∪ odds := by
    ext σ
    simp only [evens, odds, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [hunion, Finset.sum_union hdisj]
  have hbij : ∑ σ ∈ odds, ((Equiv.Perm.sign σ : ℤ) : R) *
      (MonoidAlgebra.single u (1 : R) * rowSymm R μ * MonoidAlgebra.single v (1 : R)).coeff
        (σ * t) =
      - ∑ σ ∈ evens, ((Equiv.Perm.sign σ : ℤ) : R) *
      (MonoidAlgebra.single u (1 : R) * rowSymm R μ * MonoidAlgebra.single v (1 : R)).coeff
        (σ * t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun σ => τ * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [odds, evens, Finset.mem_filter] at hσ ⊢
      exact ⟨mul_mem_colStab lam hτ_col hσ.1, by simp [map_mul, hτ_sign, hσ.2]⟩
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      rw [Finset.mem_coe, Finset.mem_filter] at hσ
      refine ⟨τ * σ, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨mul_mem_colStab lam hτ_col hσ.1, by simp [map_mul, hτ_sign, hσ.2]⟩), ?_⟩
      dsimp only; rw [← mul_assoc, hτ_sq, one_mul]
    · intro σ hσ
      simp only [odds, Finset.mem_filter] at hσ
      have hsign1 : Equiv.Perm.sign (τ * σ) = 1 := by simp [map_mul, hτ_sign, hσ.2]
      rw [hσ.2, hsign1, ← hcoeff_inv σ]
      simp
  rw [hbij, add_neg_cancel]

private lemma tabloidPairing_eq_zero_of_mem_dominanceIdeal {R : Type*} [CommRing R] {n : ℕ}
    (lam : Partition n) {a b : MonoidAlgebra R (Equiv.Perm (Fin n))}
    (ha : a ∈ jamesSpecht R lam) (hbM : b ∈ permModule R lam) (hbH : b ∈ dominanceIdeal R lam) :
    tabloidPairing R lam a b = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨t, rfl⟩
    rw [tabloidPairing_polytabloid lam t hbM]
    clear hbM
    induction hbH using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨μ, u, v, hdom, hne, rfl⟩
      exact sum_colStab_sign_mul_gen hdom hne u v t
    | zero => simp
    | add y₁ y₂ _ _ h₁ h₂ =>
      have hadd : ∀ σ, (y₁ + y₂).coeff (σ * t) = y₁.coeff (σ * t) + y₂.coeff (σ * t) :=
        fun _ => rfl
      simp only [hadd, mul_add, Finset.sum_add_distrib, h₁, h₂, add_zero]
    | smul r y _ hy =>
      have hsmul : ∀ σ, (r • y).coeff (σ * t) = r * y.coeff (σ * t) := fun _ => rfl
      simp only [hsmul]
      rw [show (∑ σ ∈ colStab lam, ((Equiv.Perm.sign σ : ℤ) : R) * (r * y.coeff (σ * t))) =
          r * ∑ σ ∈ colStab lam, ((Equiv.Perm.sign σ : ℤ) : R) * y.coeff (σ * t) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
      rw [hy, mul_zero]
  | zero => exact tabloidPairing_zero_left lam b
  | add x y _ _ hx hy => rw [tabloidPairing_add_left, hx, hy, add_zero]
  | smul r x _ hx => rw [tabloidPairing_smul_left, hx, mul_zero]

/-! ### Section 4: Unitriangularity of the Pairing Matrix on `StdTableau lam` -/

private lemma tableauDom_refl {n : ℕ} (lam : Partition n) (t : Equiv.Perm (Fin n)) :
    tableauDom lam t t := fun _ _ => le_rfl

private lemma tableauDom_trans {n : ℕ} (lam : Partition n) {t₁ t₂ t₃ : Equiv.Perm (Fin n)}
    (h₁₂ : tableauDom lam t₁ t₂) (h₂₃ : tableauDom lam t₂ t₃) : tableauDom lam t₁ t₃ :=
  fun k r => le_trans (h₁₂ k r) (h₂₃ k r)

private lemma tableauDom_antisymm {n : ℕ} (lam : Partition n) {s t : StdTableau lam}
    (h₁ : tableauDom lam s.1 t.1) (h₂ : tableauDom lam t.1 s.1) : s = t := by
  have hcard : ∀ k : Fin n, ∀ r : ℕ,
      (Finset.univ.filter (fun x : Fin n => x ≤ k ∧ rowOf lam (s.1 x) ≤ r)).card =
      (Finset.univ.filter (fun x : Fin n => x ≤ k ∧ rowOf lam (t.1 x) ≤ r)).card :=
    fun k r => le_antisymm (h₁ k r) (h₂ k r)
  have hrow_le : ∀ k : Fin n, ∀ r : ℕ, rowOf lam (s.1 k) ≤ r ↔ rowOf lam (t.1 k) ≤ r := by
    intro k r
    have hsplit : ∀ w : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun x : Fin n => x ≤ k ∧ rowOf lam (w x) ≤ r)).card =
        (Finset.univ.filter (fun x : Fin n => x < k ∧ rowOf lam (w x) ≤ r)).card +
        (if rowOf lam (w k) ≤ r then 1 else 0) := by
      intro w
      by_cases hw : rowOf lam (w k) ≤ r
      · rw [if_pos hw]
        have heq : Finset.univ.filter (fun x : Fin n => x ≤ k ∧ rowOf lam (w x) ≤ r) =
            insert k (Finset.univ.filter (fun x : Fin n => x < k ∧ rowOf lam (w x) ≤ r)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hle, hr⟩
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hlt, hr⟩
          · rintro (rfl | ⟨hlt, hr⟩)
            · exact ⟨le_rfl, hw⟩
            · exact ⟨le_of_lt hlt, hr⟩
        rw [heq, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg hw, add_zero]
        congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hle, hr⟩ => ⟨lt_of_le_of_ne hle (fun h => hw (h ▸ hr)), hr⟩,
          fun ⟨hlt, hr⟩ => ⟨le_of_lt hlt, hr⟩⟩
    have hlt_eq :
        (Finset.univ.filter (fun x : Fin n => x < k ∧ rowOf lam (s.1 x) ≤ r)).card =
        (Finset.univ.filter (fun x : Fin n => x < k ∧ rowOf lam (t.1 x) ≤ r)).card := by
      by_cases hk0 : k.val = 0
      · have h0 : ∀ x : Fin n, ¬ x < k := fun x h => by omega
        simp [h0]
      · let k' : Fin n := ⟨k.val - 1, by omega⟩
        have hiff : ∀ x : Fin n, x < k ↔ x ≤ k' := fun x => by
          simp only [Fin.lt_def, Fin.le_def, k']; omega
        simpa only [hiff] using hcard k' r
    have htot := hcard k r
    rw [hsplit s.1, hsplit t.1, hlt_eq] at htot
    by_cases hs : rowOf lam (s.1 k) ≤ r <;> by_cases ht : rowOf lam (t.1 k) ≤ r
    · simp [hs, ht]
    · simp [hs, ht] at htot
    · simp [hs, ht] at htot
    · simp [hs, ht]
  have hrow : ∀ k : Fin n, rowOf lam (s.1 k) = rowOf lam (t.1 k) := fun k =>
    le_antisymm ((hrow_le k (rowOf lam (t.1 k))).mpr le_rfl)
      ((hrow_le k (rowOf lam (s.1 k))).mp le_rfl)
  apply Subtype.ext
  rcases existsUnique_rowStandard lam t.1 with ⟨w, _, huniq⟩
  have hs_eq : s.1 = w := huniq s.1 ⟨s.2.1, (mem_rowStab_mul_inv_iff lam s.1 t.1).mpr hrow⟩
  have ht_eq : t.1 = w := huniq t.1 ⟨t.2.1, by simp [one_mem_rowStab]⟩
  exact hs_eq.trans ht_eq.symm

private lemma tabloidPairing_polytabloid_tabloidElem_self {R : Type*} [CommRing R] {n : ℕ}
    (lam : Partition n) (s : Equiv.Perm (Fin n)) :
    tabloidPairing R lam (polytabloid R lam s) (tabloidElem R lam s) = 1 := by
  rw [tabloidPairing_polytabloid lam s (Submodule.subset_span ⟨s, rfl⟩)]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [one_mul, coeff_tabloidElem, mul_inv_cancel, if_pos (one_mem_rowStab lam)]
    simp
  · intro σ hσ hne
    rw [coeff_tabloidElem, mul_assoc, mul_inv_cancel, mul_one]
    have hnot : σ ∉ rowStab lam := fun hr => hne (rowStab_inter_colStab lam hr hσ)
    simp [hnot]
  · intro hnot
    exact absurd (one_mem_colStab lam) hnot

private lemma tableauDom_of_tabloidPairing_ne_zero {R : Type*} [CommRing R] {n : ℕ}
    (lam : Partition n) (s t : StdTableau lam)
    (hne : tabloidPairing R lam (polytabloid R lam s.1) (tabloidElem R lam t.1) ≠ 0) :
    tableauDom lam t.1 s.1 := by
  rw [tabloidPairing_polytabloid lam s.1 (Submodule.subset_span ⟨t.1, rfl⟩)] at hne
  have hex : ∃ σ ∈ colStab lam, (tabloidElem R lam t.1).coeff (σ * s.1) ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    refine Finset.sum_eq_zero fun σ hσ => ?_
    rw [h σ hσ, mul_zero]
  rcases hex with ⟨σ, hσ, hcoeff⟩
  rw [coeff_tabloidElem] at hcoeff
  have hstab : σ * s.1 * t.1⁻¹ ∈ rowStab lam := by
    by_contra hnot; simp [hnot] at hcoeff
  rw [mem_rowStab_mul_inv_iff] at hstab
  intro k r
  have hpart : ∀ (f : Fin n → ℕ),
      (Finset.univ.filter (fun x : Fin n => x ≤ k ∧ f x ≤ r)).card =
      ∑ c ∈ Finset.range n,
        (Finset.univ.filter (fun x : Fin n => colOf lam (s.1 x) = c ∧ x ≤ k ∧ f x ≤ r)).card := by
    intro f
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun h => ⟨colOf lam (s.1 x), colOf_lt_n lam (s.1 x), rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    · intro c₁ _ c₂ _ hne'
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact hne' (hx₁.1.symm.trans hx₂.1)
  rw [hpart (fun x => rowOf lam (t.1 x)), hpart (fun x => rowOf lam (s.1 x))]
  refine Finset.sum_le_sum fun c _ => ?_
  let A := Finset.univ.filter (fun x : Fin n => colOf lam (s.1 x) = c ∧ x ≤ k)
  let At := Finset.univ.filter (fun x : Fin n => colOf lam (s.1 x) = c ∧ x ≤ k ∧ rowOf lam (t.1 x) ≤ r)
  let As := Finset.univ.filter (fun x : Fin n => colOf lam (s.1 x) = c ∧ x ≤ k ∧ rowOf lam (s.1 x) ≤ r)
  change At.card ≤ As.card
  have hAt_le_A : At.card ≤ A.card := Finset.card_le_card fun x hx => by
    simp only [At, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hx.2.1⟩
  have hAt_le_r : At.card ≤ r + 1 := by
    have hcard : At.card ≤ (Finset.range (r + 1)).card :=
      Finset.card_le_card_of_injOn (fun x => rowOf lam (t.1 x))
      (fun x hx => by
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2.2.2)))
      (fun x₁ hx₁ x₂ hx₂ heq => by
        rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
        have hcol1 : colOf lam (σ (s.1 x₁)) = c := by rw [(mem_colStab lam σ).mp hσ, hx₁.2.1]
        have hcol2 : colOf lam (σ (s.1 x₂)) = c := by rw [(mem_colStab lam σ).mp hσ, hx₂.2.1]
        have hrow12 : rowOf lam (σ (s.1 x₁)) = rowOf lam (σ (s.1 x₂)) :=
          (hstab x₁).trans (heq.trans (hstab x₂).symm)
        have hbox : σ (s.1 x₁) = σ (s.1 x₂) :=
          (box_eq_iff lam _ _).mpr ⟨hrow12, hcol1.trans hcol2.symm⟩
        exact s.1.injective (σ.injective hbox))
    simpa using hcard
  by_cases hle : A.card ≤ r + 1
  · have hsub : A ⊆ As := by
      intro x hx
      simp only [A, As, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.1, hx.2, ?_⟩
      by_contra hgt
      push Not at hgt
      have hinj : (Finset.range (rowOf lam (s.1 x) + 1)).card ≤ A.card := by
        refine Finset.card_le_card_of_injOn
          (fun r' => if hr' : r' ≤ rowOf lam (s.1 x) then
            s.1.symm (Classical.choose (col_box_above lam (s.1 x) hr')) else x) ?_ ?_
        · intro r' hr'
          rw [Finset.mem_coe, Finset.mem_range] at hr'
          have hrle : r' ≤ rowOf lam (s.1 x) := Nat.lt_succ_iff.mp hr'
          rw [Finset.mem_coe]
          simp only [dif_pos hrle, A, Finset.mem_filter, Finset.mem_univ, true_and]
          have hspec := Classical.choose_spec (col_box_above lam (s.1 x) hrle)
          refine ⟨by rw [Equiv.apply_symm_apply, hspec.2, hx.1], ?_⟩
          rcases eq_or_lt_of_le hrle with rfl | hlt'
          · have hbeq : Classical.choose (col_box_above lam (s.1 x) le_rfl) = s.1 x :=
              (box_eq_iff lam _ _).mpr ⟨hspec.1, hspec.2⟩
            rw [hbeq, Equiv.symm_apply_apply]
            exact hx.2
          · have hlt_x : s.1.symm (Classical.choose (col_box_above lam (s.1 x) hrle)) < x := by
              have := s.2.2 _ (s.1 x) hspec.2 (by rw [hspec.1]; exact hlt')
              simpa using this
            exact le_trans (le_of_lt hlt_x) hx.2
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
          have h1 : r₁ ≤ rowOf lam (s.1 x) := Nat.lt_succ_iff.mp hr₁
          have h2 : r₂ ≤ rowOf lam (s.1 x) := Nat.lt_succ_iff.mp hr₂
          simp only [dif_pos h1, dif_pos h2] at heq
          have hbox := s.1.symm.injective heq
          have hs1 := Classical.choose_spec (col_box_above lam (s.1 x) h1)
          have hs2 := Classical.choose_spec (col_box_above lam (s.1 x) h2)
          rw [← hs1.1, hbox, hs2.1]
      rw [Finset.card_range] at hinj
      omega
    exact le_trans hAt_le_A (Finset.card_le_card hsub)
  · push Not at hle
    have hex_ge : ∃ x₀ ∈ A, r < rowOf lam (s.1 x₀) := by
      by_contra hno
      push Not at hno
      have hcard := Finset.card_le_card_of_injOn (fun x => rowOf lam (s.1 x))
        (fun x hx => Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (hno x (Finset.mem_coe.mp hx)))))
        (fun x₁ hx₁ x₂ hx₂ heq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
          exact s.1.injective ((box_eq_iff lam _ _).mpr ⟨heq, hx₁.2.1.trans hx₂.2.1.symm⟩))
      rw [Finset.card_range] at hcard
      omega
    rcases hex_ge with ⟨x₀, hx₀, hr₀⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
    have hAs_ge : r + 1 ≤ As.card := by
      have hinj : (Finset.range (r + 1)).card ≤ As.card := by
        refine Finset.card_le_card_of_injOn
          (fun r' => if hr' : r' ≤ rowOf lam (s.1 x₀) then
            s.1.symm (Classical.choose (col_box_above lam (s.1 x₀) hr')) else x₀) ?_ ?_
        · intro r' hr'
          rw [Finset.mem_coe, Finset.mem_range] at hr'
          have hrlt : r' < rowOf lam (s.1 x₀) := lt_of_lt_of_le hr' hr₀
          have hrle : r' ≤ rowOf lam (s.1 x₀) := le_of_lt hrlt
          rw [Finset.mem_coe]
          simp only [dif_pos hrle, As, Finset.mem_filter, Finset.mem_univ, true_and]
          have hspec := Classical.choose_spec (col_box_above lam (s.1 x₀) hrle)
          refine ⟨by rw [Equiv.apply_symm_apply, hspec.2, hx₀.1], ?_,
            by rw [Equiv.apply_symm_apply, hspec.1]; omega⟩
          have hlt_x : s.1.symm (Classical.choose (col_box_above lam (s.1 x₀) hrle)) < x₀ := by
            have := s.2.2 _ (s.1 x₀) hspec.2 (by rw [hspec.1]; exact hrlt)
            simpa using this
          exact le_trans (le_of_lt hlt_x) hx₀.2
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
          have h1 : r₁ ≤ rowOf lam (s.1 x₀) := le_of_lt (lt_of_lt_of_le hr₁ hr₀)
          have h2 : r₂ ≤ rowOf lam (s.1 x₀) := le_of_lt (lt_of_lt_of_le hr₂ hr₀)
          simp only [dif_pos h1, dif_pos h2] at heq
          have hbox := s.1.symm.injective heq
          have hs1 := Classical.choose_spec (col_box_above lam (s.1 x₀) h1)
          have hs2 := Classical.choose_spec (col_box_above lam (s.1 x₀) h2)
          rw [← hs1.1, hbox, hs2.1]
      rw [Finset.card_range] at hinj
      exact hinj
    exact le_trans hAt_le_r hAs_ge


/-! ### Section 5: Unitriangular Linear Independence and Invertibility -/

private lemma unitriangular_linearIndependent {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    {α : Type*} [Fintype α] [DecidableEq α]
    (le : α → α → Prop) [DecidableRel le]
    (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hantisymm : ∀ a b, le a b → le b a → a = b)
    (v : α → M) (f : α → (M →ₗ[R] R))
    (hdiag : ∀ a, f a (v a) = 1)
    (htri : ∀ a b, f a (v b) ≠ 0 → le b a) :
    LinearIndependent R v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  have hex : ∃ a : α, c a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne hall
  let S : Finset α := Finset.univ.filter (fun a => c a ≠ 0)
  have hS : S.Nonempty := by
    rcases hex with ⟨a, ha⟩
    exact ⟨a, by simp [S, ha]⟩
  rcases Finset.exists_min_image S (fun a => (S.filter (fun b => le b a)).card) hS with
    ⟨a₀, ha₀, hmin⟩
  have ha₀_ne : c a₀ ≠ 0 := (Finset.mem_filter.mp ha₀).2
  have hzero : f a₀ (∑ b : α, c b • v b) = 0 := by rw [hsum, map_zero]
  rw [map_sum] at hzero
  have hterm : ∑ b : α, f a₀ (c b • v b) = c a₀ := by
    rw [Finset.sum_eq_single a₀]
    · rw [map_smul, hdiag a₀, smul_eq_mul, mul_one]
    · intro b _ hbne
      rw [map_smul, smul_eq_mul]
      by_cases hcb : c b = 0
      · rw [hcb, zero_mul]
      · have hzero_f : f a₀ (v b) = 0 := by
          by_contra hfb
          have hle : le b a₀ := htri a₀ b hfb
          have hbS : b ∈ S := by simp [S, hcb]
          have hsub : S.filter (fun w => le w b) ⊆ S.filter (fun w => le w a₀) := by
            intro w hw
            rw [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, htrans w b a₀ hw.2 hle⟩
          have hcard_eq : (S.filter (fun w => le w b)).card =
              (S.filter (fun w => le w a₀)).card :=
            le_antisymm (Finset.card_le_card hsub) (hmin b hbS)
          have hset_eq : S.filter (fun w => le w b) = S.filter (fun w => le w a₀) :=
            Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
          have ha₀_in : a₀ ∈ S.filter (fun w => le w a₀) :=
            Finset.mem_filter.mpr ⟨ha₀, hrefl a₀⟩
          rw [← hset_eq, Finset.mem_filter] at ha₀_in
          exact hbne (hantisymm b a₀ hle ha₀_in.2)
        rw [hzero_f, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
  rw [hterm] at hzero
  exact ha₀_ne hzero

private lemma unitriangular_bijective {R : Type*} [CommRing R]
    {α : Type*} [Fintype α] [DecidableEq α]
    (le : α → α → Prop) [DecidableRel le]
    (hrefl : ∀ a, le a a) (htrans : ∀ a b c, le a b → le b c → le a c)
    (hantisymm : ∀ a b, le a b → le b a → a = b)
    (P : α → α → R)
    (hdiag : ∀ a, P a a = 1)
    (htri : ∀ a b, P a b ≠ 0 → le b a) :
    Function.Bijective (fun (c : α → R) (a : α) => ∑ b : α, c b * P a b) := by
  constructor
  · -- Injective
    intro c₁ c₂ h
    ext a
    have hdiff : ∀ x, ∑ b : α, (c₁ b - c₂ b) * P x b = 0 := by
      intro x
      have hx := congrFun h x
      calc ∑ b : α, (c₁ b - c₂ b) * P x b
          = (∑ b : α, c₁ b * P x b) - (∑ b : α, c₂ b * P x b) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ => sub_mul _ _ _
        _ = 0 := sub_eq_zero.mpr hx
    have hli := unitriangular_linearIndependent (R := R) (M := α → R) le hrefl htrans hantisymm
      (fun b x => P x b)
      (fun a => LinearMap.proj a)
      (fun a => hdiag a)
      (fun a b hne => htri a b hne)
    rw [Fintype.linearIndependent_iff] at hli
    have h0 := hli (fun b => c₁ b - c₂ b) (by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hdiff x) a
    exact sub_eq_zero.mp h0
  · -- Surjective by strong induction on down-set cardinality
    intro y
    let rank (a : α) : ℕ := (Finset.univ.filter (fun b => le b a)).card
    have hrank_lt : ∀ {a b : α}, le b a → b ≠ a → rank b < rank a := by
      intro a b hle hne
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨Finset.mem_univ _, htrans w b a hw.2 hle⟩
      · intro heq
        have ha : a ∈ Finset.univ.filter (fun w => le w a) := by simp [hrefl a]
        rw [← heq, Finset.mem_filter] at ha
        exact hne (hantisymm b a hle ha.2)
    have hbuild : ∀ m : ℕ, ∃ c : α → R,
        ∀ a : α, rank a ≤ m → ∑ b : α, c b * P a b = y a := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun _ => 0, fun a ha => ?_⟩
        have hpos : 0 < rank a := Finset.card_pos.mpr ⟨a, by simp [hrefl a]⟩
        omega
      | succ m ih =>
        rcases ih with ⟨c₀, hc₀⟩
        let c : α → R := fun a =>
          if rank a ≤ m then c₀ a
          else y a - ∑ b ∈ Finset.univ.filter (fun b => le b a ∧ b ≠ a), c₀ b * P a b
        refine ⟨c, fun a ha => ?_⟩
        by_cases hle : rank a ≤ m
        · have heq : ∑ b : α, c b * P a b = ∑ b : α, c₀ b * P a b := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hP : P a b = 0
            · simp [hP]
            · have hba : le b a := htri a b hP
              have hrb : rank b ≤ m := by
                by_cases hba_eq : b = a
                · subst hba_eq; exact hle
                · exact le_trans (le_of_lt (hrank_lt hba hba_eq)) hle
              simp [c, hrb]
          rw [heq, hc₀ a hle]
        · have hrm : rank a = m + 1 := by omega
          have hsum_split : ∑ b : α, c b * P a b =
              c a * P a a + ∑ b ∈ Finset.univ.filter (fun b => b ≠ a), c b * P a b := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            congr 1
            refine Finset.sum_congr (by ext b; simp [ne_comm]) fun _ _ => rfl
          rw [hsum_split, hdiag a, mul_one]
          have hrest : ∑ b ∈ Finset.univ.filter (fun b => b ≠ a), c b * P a b =
              ∑ b ∈ Finset.univ.filter (fun b => le b a ∧ b ≠ a), c₀ b * P a b := by
            rw [← Finset.sum_subset (show Finset.univ.filter (fun b => le b a ∧ b ≠ a) ⊆ Finset.univ.filter (fun b => b ≠ a) from fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2⟩)]
            · refine Finset.sum_congr rfl fun b hb => ?_
              rw [Finset.mem_filter] at hb
              have hrb : rank b ≤ m := by
                have := hrank_lt hb.2.1 hb.2.2; omega
              simp [c, hrb]
            · intro b hb hnot
              rw [Finset.mem_filter] at hb
              have hnot_le : ¬ le b a := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hb.2⟩)
              have hP0 : P a b = 0 := by
                by_contra hne; exact hnot_le (htri a b hne)
              simp [hP0]
          rw [hrest]
          simp only [c, if_neg hle]
          ring
    rcases hbuild (Fintype.card α) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext a
    exact hc a (Finset.card_le_univ _)

/-! ### Section 6: James's Column Garnir Straightening -/

private lemma exists_colStandard_rep {n : ℕ} (lam : Partition n) (t : Equiv.Perm (Fin n)) :
    ∃ π ∈ colStab lam, IsColStandard lam (π * t) := by
  have hcolCard : ∀ c : ℕ, (Finset.univ.filter (fun k : Fin n => colOf lam (t k) = c)).card =
      (Finset.univ.filter (fun b : Fin n => colOf lam b = c)).card := by
    intro c
    refine Finset.card_nbij (fun k => t k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter] at hk
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩)
    · intro k₁ _ k₂ _ h; exact t.injective h
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      exact ⟨t.symm b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb.2]⟩), by simp⟩
  have hcolLen : ∀ c : ℕ, ∀ b : Fin n, colOf lam b = c →
      rowOf lam b < (Finset.univ.filter (fun b' : Fin n => colOf lam b' = c)).card := by
    intro c b hcb
    rcases col_rows_eq_range lam c with ⟨L, hL⟩
    have hcard : (Finset.univ.filter (fun b' : Fin n => colOf lam b' = c)).card = L := by
      trans (Finset.range L).card
      · refine Finset.card_nbij (rowOf lam) ?_ ?_ ?_
        · intro b' hb'
          rw [Finset.mem_coe, Finset.mem_filter] at hb'
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr ((hL _).mp ⟨b', hb'.2, rfl⟩))
        · intro b₁ hb₁ b₂ hb₂ h
          rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
          exact (box_eq_iff lam b₁ b₂).mpr ⟨h, hb₁.2.trans hb₂.2.symm⟩
        · intro r hr
          rw [Finset.mem_coe, Finset.mem_range] at hr
          rcases (hL r).mpr hr with ⟨b', hc', hr'⟩
          exact ⟨b', Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩), hr'⟩
      · exact Finset.card_range L
    rw [hcard]
    exact (hL _).mp ⟨b, hcb, rfl⟩
  let colEmb (c : ℕ) :
      Fin (Finset.univ.filter (fun b' : Fin n => colOf lam b' = c)).card ↪o Fin n :=
    (Finset.univ.filter (fun k : Fin n => colOf lam (t k) = c)).orderEmbOfFin (hcolCard c)
  let f : Fin n → Fin n := fun b =>
    colEmb (colOf lam b) ⟨rowOf lam b, hcolLen (colOf lam b) b rfl⟩
  have hf_col : ∀ b : Fin n, colOf lam (t (f b)) = colOf lam b := by
    intro b
    have hmem : f b ∈ Finset.univ.filter (fun k : Fin n => colOf lam (t k) = colOf lam b) :=
      Finset.orderEmbOfFin_mem _ _ _
    simpa using hmem
  have hf_mono : ∀ b₁ b₂ : Fin n, colOf lam b₁ = colOf lam b₂ → rowOf lam b₁ < rowOf lam b₂ →
      f b₁ < f b₂ := by
    intro b₁ b₂ hcol hrow
    dsimp only [f]
    have hlt : rowOf lam b₁ < (Finset.univ.filter (fun b' : Fin n => colOf lam b' = colOf lam b₂)).card :=
      hcol ▸ hcolLen (colOf lam b₁) b₁ rfl
    have heq1 : colEmb (colOf lam b₁) ⟨rowOf lam b₁, hcolLen (colOf lam b₁) b₁ rfl⟩ =
        colEmb (colOf lam b₂) ⟨rowOf lam b₁, hlt⟩ := by
      generalize hcolLen (colOf lam b₁) b₁ rfl = h1
      revert h1 hlt
      rw [hcol]
      intro h1 hlt; rfl
    rw [heq1]
    exact (colEmb (colOf lam b₂)).strictMono (Fin.mk_lt_mk.mpr hrow)
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    have hcol : colOf lam b₁ = colOf lam b₂ := by
      rw [← hf_col b₁, h, hf_col b₂]
    apply (box_eq_iff lam b₁ b₂).mpr
    refine ⟨?_, hcol⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hf_mono b₁ b₂ hcol hlt) h
    · exact ne_of_gt (hf_mono b₂ b₁ hcol.symm hgt) h
  let w_inv : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let w : Equiv.Perm (Fin n) := w_inv.symm
  refine ⟨w * t⁻¹, ?_, ?_⟩
  · rw [mem_colStab]
    intro b
    have h1 := hf_col (w (t⁻¹ b))
    have h2 : f (w (t⁻¹ b)) = t⁻¹ b := w_inv.apply_symm_apply (t⁻¹ b)
    rw [h2] at h1
    simpa using h1.symm
  · have hwt : w * t⁻¹ * t = w := by simp
    rw [hwt]
    intro b₁ b₂ hcol hrow
    exact hf_mono b₁ b₂ hcol hrow

private lemma polytabloid_colStab {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ colStab lam) (t : Equiv.Perm (Fin n)) :
    polytabloid R lam (π * t) = ((Equiv.Perm.sign π : ℤ) : R) • polytabloid R lam t := by
  rw [polytabloid_eq_sum, polytabloid_eq_sum, Finset.smul_sum]
  refine Finset.sum_nbij (fun σ => σ * π) ?_ ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_coe.mpr (mul_mem_colStab lam (Finset.mem_coe.mp hσ) hπ)
  · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
  · intro σ hσ
    refine ⟨σ * π⁻¹, Finset.mem_coe.mpr (mul_mem_colStab lam (Finset.mem_coe.mp hσ)
      (inv_mem_colStab lam hπ)), ?_⟩
    simp
  · intro σ _
    rw [smul_smul, ← mul_assoc]
    congr 1
    have hmul : ((Equiv.Perm.sign (σ * π) : ℤ) : R) =
        ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R) := by
      simp [map_mul]
    have hsq : ((Equiv.Perm.sign π : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [hmul]
    calc ((Equiv.Perm.sign σ : ℤ) : R)
        = ((Equiv.Perm.sign σ : ℤ) : R) * 1 := (mul_one _).symm
      _ = ((Equiv.Perm.sign σ : ℤ) : R) * (((Equiv.Perm.sign π : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R)) := by
          rw [hsq]
      _ = ((Equiv.Perm.sign π : ℤ) : R) * (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R)) := by
          ring

private def colWeight {n : ℕ} (lam : Partition n) (t : Equiv.Perm (Fin n)) : ℕ :=
  ∑ b : Fin n, (t.symm b).val * (n * n + 1) ^ (n - 1 - colOf lam b)

private lemma colWeight_colStab {n : ℕ} (lam : Partition n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ colStab lam) (t : Equiv.Perm (Fin n)) :
    colWeight lam (π * t) = colWeight lam t := by
  unfold colWeight
  refine Finset.sum_nbij (fun b => π.symm b) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · intro b₁ _ b₂ _ h; exact π.symm.injective h
  · intro b _; exact ⟨π b, Finset.mem_coe.mpr (Finset.mem_univ _), by simp⟩
  · intro b _
    have hcol : colOf lam (π.symm b) = colOf lam b := (mem_colStab lam π⁻¹).mp (inv_mem_colStab lam hπ) b
    have hsymm : (π * t).symm b = t.symm (π.symm b) := by
      change (π * t)⁻¹ b = t⁻¹ (π⁻¹ b)
      rw [mul_inv_rev]; rfl
    rw [hcol, hsymm]

private lemma exists_adj_row_descent {n : ℕ} (lam : Partition n) {t : Equiv.Perm (Fin n)}
    (hnot : ¬ IsRowStandard lam t) :
    ∃ b₁ b₂ : Fin n, rowOf lam b₁ = rowOf lam b₂ ∧ colOf lam b₂ = colOf lam b₁ + 1 ∧
      t.symm b₂ < t.symm b₁ := by
  by_contra hno
  push Not at hno
  apply hnot
  intro b₁ b₂ hrow hcol
  -- Induct on `d = colOf lam b₂ - colOf lam b₁`
  have hind : ∀ d : ℕ, ∀ x y : Fin n,
      rowOf lam x = rowOf lam y → colOf lam y = colOf lam x + (d + 1) →
      t.symm x < t.symm y := by
    intro d
    induction d with
    | zero =>
      intro x y hr hc
      have hle := hno x y hr hc
      exact lt_of_le_of_ne hle (fun heq => by
        have hxy := t.symm.injective heq
        subst hxy; omega)
    | succ d ih =>
      intro x y hr hc
      have hclt : colOf lam x + 1 < lam.parts[rowOf lam y]'(rowOf_lt lam y) := by
        have := colOf_lt lam y; omega
      rcases box_exists lam (rowOf_lt lam y) hclt with ⟨z, hrz, hcz⟩
      have h1 : t.symm x < t.symm z := by
        have hle := hno x z (hr.trans hrz.symm) hcz
        exact lt_of_le_of_ne hle (fun heq => by
          have hxz := t.symm.injective heq
          subst hxz; omega)
      have h2 : t.symm z < t.symm y := ih z y hrz (by omega)
      exact lt_trans h1 h2
  exact hind (colOf lam b₂ - colOf lam b₁ - 1) b₁ b₂ hrow (by omega)

/-- General sign-reversing involution lemma: if `S` is a subset of permutations closed under
left multiplication by a transposition `τ` with `τ ∈ S`, and `f : Perm (Fin n) → M` is
invariant under `σ ↦ τ * σ`, then `∑ σ ∈ S, sgn(σ) • f σ = 0`. -/
private lemma sum_sign_smul_eq_zero_of_swap {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    (S : Finset (Equiv.Perm (Fin n))) (a b : Fin n) (hab : a ≠ b)
    (hclosed : ∀ σ ∈ S, Equiv.swap a b * σ ∈ S)
    (f : Equiv.Perm (Fin n) → M)
    (hinv : ∀ σ ∈ S, f (Equiv.swap a b * σ) = f σ) :
    ∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : R) • f σ = 0 := by
  let τ := Equiv.swap a b
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hab
  have hτ_sq : τ * τ = 1 := Equiv.swap_mul_self a b
  let evens := S.filter (fun σ => Equiv.Perm.sign σ = 1)
  let odds := S.filter (fun σ => Equiv.Perm.sign σ = -1)
  have hdisj : Disjoint evens odds := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [evens, odds, Finset.mem_filter] at h1 h2
    exact absurd (h1.2.symm.trans h2.2) (by decide)
  have hunion : S = evens ∪ odds := by
    ext σ
    simp only [evens, odds, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [hunion, Finset.sum_union hdisj]
  have hbij : ∑ σ ∈ odds, ((Equiv.Perm.sign σ : ℤ) : R) • f σ =
      - ∑ σ ∈ evens, ((Equiv.Perm.sign σ : ℤ) : R) • f σ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun σ => τ * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      exact Finset.mem_filter.mpr
        ⟨hclosed σ hσ.1, by simp [map_mul, hτ_sign, hσ.2]⟩
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ hσ
      rw [Finset.mem_coe, Finset.mem_filter] at hσ
      refine ⟨τ * σ, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hclosed σ hσ.1, by simp [map_mul, hτ_sign, hσ.2]⟩), ?_⟩
      dsimp only; rw [← mul_assoc, hτ_sq, one_mul]
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      have hsign1 : Equiv.Perm.sign (τ * σ) = 1 := by simp [map_mul, hτ_sign, hσ.2]
      have hfeq : f (τ * σ) = f σ := hinv σ hσ.1
      rw [hσ.2, hsign1, hfeq]
      simp
  rw [hbij, add_neg_cancel]

/-- Given a finite subset `X ⊆ Fin n` and a subset `A ⊆ X`, construct for each `S ⊆ X` with
`|S| = |A|` a permutation `ρ_S ∈ Perm (Fin n)` supported on `X` that maps `S` bijectively onto
`A`, with `ρ_A = 1`. -/
private lemma exists_subset_coset_reps {n : ℕ} (X A : Finset (Fin n)) (hAX : A ⊆ X) :
    ∃ ρ : Finset (Fin n) → Equiv.Perm (Fin n),
      ρ A = 1 ∧
      ∀ S ∈ X.powersetCard A.card,
        (∀ b, b ∉ X → ρ S b = b) ∧
        (∀ b, b ∈ S ↔ ρ S b ∈ A) := by
  classical
  have hex : ∀ S ∈ X.powersetCard A.card,
      ∃ σ : Equiv.Perm (Fin n), (∀ b, b ∉ X → σ b = b) ∧ (∀ b, b ∈ S ↔ σ b ∈ A) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hcomp_card : (X \ S).card = (X \ A).card := by
      rw [Finset.card_sdiff_of_subset hS.1, Finset.card_sdiff_of_subset hAX, hS.2]
    have he1 : Nonempty (S ≃ A) :=
      ⟨Fintype.equivOfCardEq (by simp [hS.2])⟩
    have he2 : Nonempty ((X \ S : Finset (Fin n)) ≃ (X \ A : Finset (Fin n))) :=
      ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcomp_card)⟩
    rcases he1 with ⟨eA⟩
    rcases he2 with ⟨eB⟩
    let fwd : Fin n → Fin n := fun b =>
      if hbS : b ∈ S then (eA ⟨b, hbS⟩).1
      else if hbX : b ∈ X then (eB ⟨b, Finset.mem_sdiff.mpr ⟨hbX, hbS⟩⟩).1
      else b
    let bwd : Fin n → Fin n := fun b =>
      if hbA : b ∈ A then (eA.symm ⟨b, hbA⟩).1
      else if hbX : b ∈ X then (eB.symm ⟨b, Finset.mem_sdiff.mpr ⟨hbX, hbA⟩⟩).1
      else b
    have hleft : Function.LeftInverse bwd fwd := by
      intro b
      dsimp only [fwd, bwd]
      by_cases hbS : b ∈ S
      · simp only [dif_pos hbS]
        have hmemA : (eA ⟨b, hbS⟩).1 ∈ A := (eA ⟨b, hbS⟩).2
        simp only [dif_pos hmemA, Subtype.coe_eta, Equiv.symm_apply_apply]
      · simp only [dif_neg hbS]
        by_cases hbX : b ∈ X
        · simp only [dif_pos hbX]
          have hmemXA := (eB ⟨b, Finset.mem_sdiff.mpr ⟨hbX, hbS⟩⟩).2
          rw [Finset.mem_sdiff] at hmemXA
          simp only [dif_neg hmemXA.2, dif_pos hmemXA.1, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [dif_neg hbX]
          have hnotA : b ∉ A := fun h => hbX (hAX h)
          simp only [dif_neg hnotA]
    have hright : Function.RightInverse bwd fwd := by
      intro b
      dsimp only [fwd, bwd]
      by_cases hbA : b ∈ A
      · simp only [dif_pos hbA]
        have hmemS : (eA.symm ⟨b, hbA⟩).1 ∈ S := (eA.symm ⟨b, hbA⟩).2
        simp only [dif_pos hmemS, Subtype.coe_eta, Equiv.apply_symm_apply]
      · simp only [dif_neg hbA]
        by_cases hbX : b ∈ X
        · simp only [dif_pos hbX]
          have hmemXS := (eB.symm ⟨b, Finset.mem_sdiff.mpr ⟨hbX, hbA⟩⟩).2
          rw [Finset.mem_sdiff] at hmemXS
          simp only [dif_neg hmemXS.2, dif_pos hmemXS.1, Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [dif_neg hbX]
          have hnotS : b ∉ S := fun h => hbX (hS.1 h)
          simp only [dif_neg hnotS]
    let σ : Equiv.Perm (Fin n) := ⟨fwd, bwd, hleft, hright⟩
    refine ⟨σ, ?_, ?_⟩
    · intro b hbX
      have hnotS : b ∉ S := fun h => hbX (hS.1 h)
      simp [σ, fwd, hnotS, hbX]
    · intro b
      dsimp only [σ, Equiv.coe_fn_mk, fwd]
      by_cases hbS : b ∈ S
      · simp only [hbS, ↓reduceDIte, true_iff]; exact (eA ⟨b, hbS⟩).2
      · simp only [hbS, ↓reduceDIte, false_iff]
        by_cases hbX : b ∈ X
        · simp only [dif_pos hbX]
          exact (Finset.mem_sdiff.mp (eB ⟨b, Finset.mem_sdiff.mpr ⟨hbX, hbS⟩⟩).2).2
        · simp only [dif_neg hbX]
          exact fun h => hbX (hAX h)
  refine ⟨fun S => if hS : S = A then 1 else if hmem : S ∈ X.powersetCard A.card then
      Classical.choose (hex S hmem) else 1, ?_, ?_⟩
  · simp
  · intro S hS
    by_cases hSA : S = A
    · subst hSA; simp
    · simp only [dif_neg hSA, dif_pos hS]
      exact Classical.choose_spec (hex S hS)

private lemma jamesSpecht_span_std {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n) :
    Submodule.span R (Set.range (fun s : StdTableau lam => jamesElem R lam s.1)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  -- Reduce to showing every `jamesElem R lam t` is in the span
  suffices hgen : ∀ t : Equiv.Perm (Fin n),
      jamesElem R lam t ∈ Submodule.span R (Set.range (fun s : StdTableau lam => jamesElem R lam s.1)) by
    rcases x with ⟨a, ha⟩
    induction ha using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨t, rfl⟩
      exact hgen t
    | zero => exact Submodule.zero_mem _
    | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
      exact Submodule.add_mem _ (ih₁ trivial) (ih₂ trivial)
    | smul r y hy ih =>
      exact Submodule.smul_mem _ r (ih trivial)
  -- Strong induction on `colWeight lam t`
  intro t
  induction hW : colWeight lam t using Nat.strong_induction_on generalizing t with
  | h W ih =>
    -- First sort columns so we may assume `IsColStandard lam t`
    rcases exists_colStandard_rep lam t with ⟨π, hπ, hcolstd⟩
    have hpt : jamesElem R lam t =
        ((Equiv.Perm.sign π : ℤ) : R) • jamesElem R lam (π * t) := by
      apply Subtype.ext
      change polytabloid R lam t = ((Equiv.Perm.sign π : ℤ) : R) • polytabloid R lam (π * t)
      rw [polytabloid_colStab lam hπ t, smul_smul]
      have hsq : ((Equiv.Perm.sign π : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [hsq, one_smul]
    rw [hpt]
    apply Submodule.smul_mem
    have hW' : colWeight lam (π * t) = W := (colWeight_colStab lam hπ t).trans hW
    set t' := π * t
    by_cases hrowstd : IsRowStandard lam t'
    · exact Submodule.subset_span ⟨⟨t', ⟨hrowstd, hcolstd⟩⟩, rfl⟩
    · -- Column Garnir step at an adjacent row descent `(b₁, b₂)`
      rcases exists_adj_row_descent lam hrowstd with ⟨b₁, b₂, hrow12, hcol12, hdesc⟩
      let r := rowOf lam b₁
      let c := colOf lam b₁
      let A : Finset (Fin n) := Finset.univ.filter (fun b => colOf lam b = c ∧ r ≤ rowOf lam b)
      let B : Finset (Fin n) := Finset.univ.filter (fun b => colOf lam b = c + 1 ∧ rowOf lam b ≤ r)
      let X : Finset (Fin n) := A ∪ B
      have hAX : A ⊆ X := Finset.subset_union_left
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro b hbA hbB
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hbA hbB
        omega
      rcases exists_subset_coset_reps X A hAX with ⟨ρ, hρA, hρspec⟩
      -- Garnir identity: `∑ S ∈ X.powersetCard A.card, sgn(ρ S) • polytabloid (ρ S * t') = 0`
      have hgarnir : ∑ S ∈ X.powersetCard A.card,
          ((Equiv.Perm.sign (ρ S) : ℤ) : R) • polytabloid R lam (ρ S * t') = 0 := by
        let SX : Finset (Equiv.Perm (Fin n)) :=
          Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ b, b ∉ X → σ b = b)
        let SAB : Finset (Equiv.Perm (Fin n)) :=
          SX.filter (fun σ => σ ∈ colStab lam)
        -- Every `σ ∈ SX` decomposes uniquely as `π₁ * ρ S` with `π₁ ∈ SAB` and `S ∈ X.powersetCard A.card`
        have hdecomp : ∀ σ ∈ SX,
            ∃! p : Equiv.Perm (Fin n) × Finset (Fin n),
              p.1 ∈ SAB ∧ p.2 ∈ X.powersetCard A.card ∧ σ = p.1 * ρ p.2 := by
          intro σ hσ
          have hσX : ∀ b, b ∉ X → σ b = b := (Finset.mem_filter.mp hσ).2
          have hσ_memX : ∀ b, b ∈ X ↔ σ b ∈ X := fun b => by
            constructor
            · intro hb; by_contra hnot
              have h1 := hσX (σ b) hnot
              have hfix : σ b = b := σ.injective h1
              exact hnot (hfix.symm ▸ hb)
            · intro hb; by_contra hnot
              rw [hσX b hnot] at hb; exact hnot hb
          let S : Finset (Fin n) := Finset.univ.filter (fun b => σ b ∈ A)
          have hSX_sub : S ⊆ X := fun b hb =>
            (hσ_memX b).mpr (hAX (Finset.mem_filter.mp hb).2)
          have hScard : S.card = A.card := by
            refine Finset.card_nbij (fun b => σ b) ?_ ?_ ?_
            · intro b hb
              rw [Finset.mem_coe, Finset.mem_filter] at hb
              exact Finset.mem_coe.mpr hb.2
            · intro x _ y _ h; exact σ.injective h
            · intro a ha
              exact ⟨σ.symm a, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simpa using Finset.mem_coe.mp ha⟩), by simp⟩
          have hSmem : S ∈ X.powersetCard A.card := Finset.mem_powersetCard.mpr ⟨hSX_sub, hScard⟩
          have hρS := hρspec S hSmem
          let π₁ := σ * (ρ S)⁻¹
          have hπ₁_SX : π₁ ∈ SX := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun b hbX => ?_⟩
            have h1 : (ρ S)⁻¹ b = b := by
              have := hρS.1 b hbX
              simpa [Equiv.symm_apply_eq] using this.symm
            change σ ((ρ S)⁻¹ b) = b
            rw [h1, hσX b hbX]
          have hπ₁_col : π₁ ∈ colStab lam := by
            rw [mem_colStab]
            intro b
            by_cases hbX : b ∈ X
            · by_cases hbA : b ∈ A
              · have hpreS : (ρ S)⁻¹ b ∈ S := (hρS.2 ((ρ S)⁻¹ b)).mpr (by simpa using hbA)
                have hmemA : σ ((ρ S)⁻¹ b) ∈ A := (Finset.mem_filter.mp hpreS).2
                have hc1 : colOf lam b = c := (Finset.mem_filter.mp hbA).2.1
                have hc2 : colOf lam (σ ((ρ S)⁻¹ b)) = c := (Finset.mem_filter.mp hmemA).2.1
                exact hc2.trans hc1.symm
              · have hbB : b ∈ B := by
                  rcases Finset.mem_union.mp hbX with h | h
                  · exact absurd h hbA
                  · exact h
                have hpreX : (ρ S)⁻¹ b ∈ X := by
                  by_contra hnot
                  have h1 := hρS.1 ((ρ S)⁻¹ b) hnot
                  have h2 : b = (ρ S)⁻¹ b := by simpa using h1
                  exact hnot (h2 ▸ hbX)
                have hpreNotS : (ρ S)⁻¹ b ∉ S := fun h => hbA (by simpa using (hρS.2 _).mp h)
                have hnotA : σ ((ρ S)⁻¹ b) ∉ A := fun h => hpreNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hmemX' : σ ((ρ S)⁻¹ b) ∈ X := (hσ_memX _).mp hpreX
                have hmemB : σ ((ρ S)⁻¹ b) ∈ B := by
                  rcases Finset.mem_union.mp hmemX' with h | h
                  · exact absurd h hnotA
                  · exact h
                have hc1 : colOf lam b = c + 1 := (Finset.mem_filter.mp hbB).2.1
                have hc2 : colOf lam (σ ((ρ S)⁻¹ b)) = c + 1 := (Finset.mem_filter.mp hmemB).2.1
                exact hc2.trans hc1.symm
            · have hfix : π₁ b = b := (Finset.mem_filter.mp hπ₁_SX).2 b hbX
              rw [hfix]
          refine ⟨(π₁, S), ⟨Finset.mem_filter.mpr ⟨hπ₁_SX, hπ₁_col⟩, hSmem, by simp [π₁]⟩, ?_⟩
          rintro ⟨π₂, S₂⟩ ⟨hπ₂, hS₂, heq⟩
          have hS₂_eq : S₂ = S := by
            ext b
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [heq, (hρspec S₂ hS₂).2]
            have hπ₂_SX := (Finset.mem_filter.mp hπ₂).1
            have hπ₂_col := (Finset.mem_filter.mp hπ₂).2
            constructor
            · intro hA
              have hmemX' : π₂ (ρ S₂ b) ∈ X := by
                by_contra hnot
                have h1 := (Finset.mem_filter.mp hπ₂_SX).2 (π₂ (ρ S₂ b)) hnot
                have hfix : π₂ (ρ S₂ b) = ρ S₂ b := π₂.injective h1
                exact hnot (hfix.symm ▸ hAX hA)
              rcases Finset.mem_union.mp hmemX' with h | h
              · exact h
              · have hc1 : colOf lam (ρ S₂ b) = c := (Finset.mem_filter.mp hA).2.1
                have hc2 : colOf lam (π₂ (ρ S₂ b)) = c + 1 := (Finset.mem_filter.mp h).2.1
                have hc3 := (mem_colStab lam π₂).mp hπ₂_col (ρ S₂ b)
                omega
            · intro hA
              change π₂ (ρ S₂ b) ∈ A at hA
              have hmemX' : ρ S₂ b ∈ X := by
                by_contra hnot
                have h1 := (Finset.mem_filter.mp hπ₂_SX).2 (ρ S₂ b) hnot
                rw [h1] at hA
                exact hnot (hAX hA)
              rcases Finset.mem_union.mp hmemX' with h | h
              · exact h
              · have hc1 : colOf lam (ρ S₂ b) = c + 1 := (Finset.mem_filter.mp h).2.1
                have hc2 : colOf lam (π₂ (ρ S₂ b)) = c := (Finset.mem_filter.mp hA).2.1
                have hc3 := (mem_colStab lam π₂).mp hπ₂_col (ρ S₂ b)
                omega
          subst hS₂_eq
          have hπ₂_eq : π₂ = π₁ := by
            simp only [π₁]; rw [heq, mul_inv_cancel_right]
          exact Prod.ext hπ₂_eq rfl
        -- Show `∑ S, sgn(ρ S) • polytabloid (ρ S * t') = 0` by checking coefficient at every `w`
        -- Even cleaner: multiply by `|SAB|`? NO! Use left coset reps of `SAB` in `colStab lam`!
        -- Actually, `colAntisymm * ∑_S sgn(ρ S) • single (ρ S) 1`:
        -- Write `colStab lam` as a disjoint union of left cosets `u * SAB` via Quotient of subgroup!
        let H_col : Subgroup (Equiv.Perm (Fin n)) :=
          { carrier := { w | w ∈ colStab lam }
            mul_mem' := fun ha hb => mul_mem_colStab lam ha hb
            one_mem' := one_mem_colStab lam
            inv_mem' := fun ha => inv_mem_colStab lam ha }
        let K_ab : Subgroup (Equiv.Perm (Fin n)) :=
          { carrier := { w | w ∈ SAB }
            mul_mem' := fun {a c'} ha hc' => by
              rw [Set.mem_ofPred_eq, Finset.mem_filter] at ha hc' ⊢
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hbX => ?_⟩,
                mul_mem_colStab lam ha.2 hc'.2⟩
              change a (c' b) = b
              rw [(Finset.mem_filter.mp hc'.1).2 b hbX, (Finset.mem_filter.mp ha.1).2 b hbX]
            one_mem' := by simp [SAB, SX, one_mem_colStab]
            inv_mem' := fun {a} ha => by
              rw [Set.mem_ofPred_eq, Finset.mem_filter] at ha ⊢
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hbX => ?_⟩,
                inv_mem_colStab lam ha.2⟩
              have := (Finset.mem_filter.mp ha.1).2 b hbX
              simpa [Equiv.symm_apply_eq] using this.symm }
        -- Key identity: for EVERY `u ∈ colStab lam`,
        -- `rowSymm R lam * single u 1 * ∑ σ ∈ SX, sgn(σ) • single σ 1 = 0`
        have hkill : ∀ u ∈ colStab lam,
            ∑ σ ∈ SX, ((Equiv.Perm.sign σ : ℤ) : R) • tabloidElem R lam (u * σ * t') = 0 := by
          intro u hu
          -- Pigeonhole on `rowOf lam ∘ u : X → Fin (colLen c)`!
          rcases col_rows_eq_range lam c with ⟨L, hL⟩
          have hA_card : A.card = L - r := by
            have h1 : A.card = (Finset.Ico r L).card := by
              refine Finset.card_nbij (rowOf lam) ?_ ?_ ?_
              · intro b hb
                rw [Finset.mem_coe, Finset.mem_filter] at hb
                exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr
                  ⟨hb.2.2, (hL _).mp ⟨b, hb.2.1, rfl⟩⟩)
              · intro x₁ hx₁ x₂ hx₂ h
                rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
                exact (box_eq_iff lam x₁ x₂).mpr ⟨h, hx₁.2.1.trans hx₂.2.1.symm⟩
              · intro r' hr'
                rw [Finset.mem_coe, Finset.mem_Ico] at hr'
                rcases (hL r').mpr hr'.2 with ⟨b, hc, hrb⟩
                exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hc, hrb.symm ▸ hr'.1⟩), hrb⟩
            rw [h1, Nat.card_Ico]
          have hB_card : B.card = r + 1 := by
            have h1 : B.card = (Finset.range (r + 1)).card := by
              refine Finset.card_nbij (rowOf lam) ?_ ?_ ?_
              · intro b hb
                rw [Finset.mem_coe, Finset.mem_filter] at hb
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hb.2.2))
              · intro x₁ hx₁ x₂ hx₂ h
                rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
                exact (box_eq_iff lam x₁ x₂).mpr ⟨h, hx₁.2.1.trans hx₂.2.1.symm⟩
              · intro r' hr'
                rw [Finset.mem_coe, Finset.mem_range] at hr'
                have hrle : r' ≤ rowOf lam b₂ := by omega
                rcases col_box_above lam b₂ hrle with ⟨b, hrb, hcb⟩
                exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hcb.trans hcol12, hrb.symm ▸ Nat.lt_succ_iff.mp hr'⟩), hrb⟩
            rw [h1, Finset.card_range]
          have hr_lt_L : r < L := (hL r).mp ⟨b₁, rfl, rfl⟩
          have hX_card : X.card = L + 1 := by
            rw [Finset.card_union_of_disjoint hAB_disj, hA_card, hB_card]; omega
          have hrow_lt_L : ∀ x ∈ X, rowOf lam (u x) < L := by
            intro x hx
            have hcol_ux : colOf lam (u x) = colOf lam x := (mem_colStab lam u).mp hu x
            rcases Finset.mem_union.mp hx with hxA | hxB
            · have hcx : colOf lam x = c := (Finset.mem_filter.mp hxA).2.1
              exact (hL _).mp ⟨u x, hcol_ux.trans hcx, rfl⟩
            · have hcx : colOf lam x = c + 1 := (Finset.mem_filter.mp hxB).2.1
              have hclt : c < lam.parts[rowOf lam (u x)]'(rowOf_lt lam (u x)) := by
                have := colOf_lt lam (u x); omega
              rcases box_exists lam (rowOf_lt lam (u x)) hclt with ⟨b', hrb', hcb'⟩
              exact (hL _).mp ⟨b', hcb', hrb'⟩
          -- By Pigeonhole, `∃ x₁ ≠ x₂ ∈ X` with `rowOf lam (u x₁) = rowOf lam (u x₂)`
          have hpig : ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ ≠ x₂ ∧ rowOf lam (u x₁) = rowOf lam (u x₂) := by
            by_contra hno
            push Not at hno
            have hle : X.card ≤ (Finset.range L).card := by
              refine Finset.card_le_card_of_injOn (fun x => rowOf lam (u x)) ?_ ?_
              · intro x hx
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hrow_lt_L x (Finset.mem_coe.mp hx)))
              · intro x₁ hx₁ x₂ hx₂ heq
                by_contra hne
                exact hno x₁ (Finset.mem_coe.mp hx₁) x₂ (Finset.mem_coe.mp hx₂) hne heq
            rw [Finset.card_range, hX_card] at hle
            omega
          rcases hpig with ⟨x₁, hx₁, x₂, hx₂, hne12, hrow_eq⟩
          refine sum_sign_smul_eq_zero_of_swap SX x₁ x₂ hne12 ?_ (fun σ => tabloidElem R lam (u * σ * t')) ?_
          · intro σ hσ
            rw [Finset.mem_filter] at hσ ⊢
            refine ⟨Finset.mem_univ _, fun b hbX => ?_⟩
            have hσb : σ b = b := hσ.2 b hbX
            have hb1 : b ≠ x₁ := fun h => hbX (h ▸ hx₁)
            have hb2 : b ≠ x₂ := fun h => hbX (h ▸ hx₂)
            change Equiv.swap x₁ x₂ (σ b) = b
            rw [hσb, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
          · intro σ _
            have hswap_row : u * Equiv.swap x₁ x₂ * u⁻¹ ∈ rowStab lam := by
              rw [mem_rowStab]
              intro b
              by_cases h1 : u⁻¹ b = x₁
              · have hb : b = u x₁ := by rw [← h1]; simp
                subst hb; simp [hrow_eq]
              · by_cases h2 : u⁻¹ b = x₂
                · have hb : b = u x₂ := by rw [← h2]; simp
                  subst hb; simp [hrow_eq]
                · change rowOf lam (u (Equiv.swap x₁ x₂ (u⁻¹ b))) = rowOf lam b
                  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp
            have hrew : u * (Equiv.swap x₁ x₂ * σ) * t' =
                (u * Equiv.swap x₁ x₂ * u⁻¹) * (u * σ * t') := by
              simp [mul_assoc]
            rw [hrew]
            exact tabloidElem_eq_of_rowStab lam hswap_row (u * σ * t')
        -- Now express `∑ S, sgn(ρ S) • polytabloid (ρ S * t')` as a sum over left cosets of `K_ab` in `H_col`
        -- Pick one representative `u ∈ colStab lam` for each left coset `q : Equiv.Perm (Fin n) ⧸ K_ab` intersecting `colStab lam`
        let Q : Finset (Equiv.Perm (Fin n) ⧸ K_ab) :=
          (colStab lam).image (QuotientGroup.mk : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) ⧸ K_ab)
        have hQ_rep : ∀ q ∈ Q, ∃ u ∈ colStab lam, (QuotientGroup.mk u : Equiv.Perm (Fin n) ⧸ K_ab) = q := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
          exact ⟨u, hu, rfl⟩
        let rep (q : Equiv.Perm (Fin n) ⧸ K_ab) : Equiv.Perm (Fin n) :=
          if hq : q ∈ Q then Classical.choose (hQ_rep q hq) else 1
        have hrep_col : ∀ q ∈ Q, rep q ∈ colStab lam := fun q hq => by
          simp only [rep, dif_pos hq]; exact (Classical.choose_spec (hQ_rep q hq)).1
        have hrep_mk : ∀ q ∈ Q, (QuotientGroup.mk (rep q) : Equiv.Perm (Fin n) ⧸ K_ab) = q := fun q hq => by
          simp only [rep, dif_pos hq]; exact (Classical.choose_spec (hQ_rep q hq)).2
        -- Bijection `(Q ×ˢ SAB) ≃ colStab lam` via `(q, π₁) ↦ rep q * π₁`
        have hsum_col : ∀ f : Equiv.Perm (Fin n) → MonoidAlgebra R (Equiv.Perm (Fin n)),
            ∑ w ∈ colStab lam, f w = ∑ q ∈ Q, ∑ π₁ ∈ SAB, f (rep q * π₁) := by
          intro f
          rw [← Finset.sum_product']
          symm
          refine Finset.sum_nbij (fun p => rep p.1 * p.2) ?_ ?_ ?_ ?_
          · rintro ⟨q, π₁⟩ hp
            rw [Finset.mem_product] at hp
            exact mul_mem_colStab lam (hrep_col q hp.1)
              (Finset.mem_filter.mp hp.2).2
          · rintro ⟨q₁, π₁⟩ hp₁ ⟨q₂, π₂⟩ hp₂ heq
            rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
            have hq : q₁ = q₂ := by
              rw [← hrep_mk q₁ hp₁.1, ← hrep_mk q₂ hp₂.1]
              apply QuotientGroup.eq.mpr
              have hrel : (rep q₁)⁻¹ * rep q₂ = π₁ * π₂⁻¹ := by
                have := congrArg (fun z => (rep q₁)⁻¹ * z * π₂⁻¹) heq
                simpa [mul_assoc] using this.symm
              rw [hrel]
              exact K_ab.mul_mem hp₁.2 (K_ab.inv_mem hp₂.2)
            subst hq
            exact Prod.ext rfl (mul_left_cancel heq)
          · intro w hw
            have hw' := Finset.mem_coe.mp hw
            let q : Equiv.Perm (Fin n) ⧸ K_ab := QuotientGroup.mk w
            have hq : q ∈ Q := Finset.mem_image.mpr ⟨w, hw', rfl⟩
            have hmemK : (rep q)⁻¹ * w ∈ K_ab := QuotientGroup.eq.mp (hrep_mk q hq)
            refine ⟨(q, (rep q)⁻¹ * w), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hq, hmemK⟩), ?_⟩
            simp
          · intro _ _; rfl
        -- Expand LHS using `polytabloid_eq_sum`, `hsum_col`, and `hdecomp`
        calc ∑ S ∈ X.powersetCard A.card,
              ((Equiv.Perm.sign (ρ S) : ℤ) : R) • polytabloid R lam (ρ S * t')
            = ∑ S ∈ X.powersetCard A.card, ∑ w ∈ colStab lam,
                (((Equiv.Perm.sign w : ℤ) : R) * ((Equiv.Perm.sign (ρ S) : ℤ) : R)) •
                  tabloidElem R lam (w * (ρ S * t')) := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [polytabloid_eq_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [smul_smul, mul_comm]
          _ = ∑ S ∈ X.powersetCard A.card, ∑ q ∈ Q, ∑ π₁ ∈ SAB,
                (((Equiv.Perm.sign (rep q * π₁) : ℤ) : R) * ((Equiv.Perm.sign (ρ S) : ℤ) : R)) •
                  tabloidElem R lam ((rep q * π₁) * (ρ S * t')) := by
              refine Finset.sum_congr rfl fun S _ => hsum_col _
          _ = ∑ q ∈ Q, ((Equiv.Perm.sign (rep q) : ℤ) : R) •
                ∑ S ∈ X.powersetCard A.card, ∑ π₁ ∈ SAB,
                  ((Equiv.Perm.sign (π₁ * ρ S) : ℤ) : R) •
                    tabloidElem R lam (rep q * (π₁ * ρ S) * t') := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun π₁ _ => ?_
              rw [smul_smul]
              congr 1
              · simp [map_mul, mul_assoc]
          _ = ∑ q ∈ Q, ((Equiv.Perm.sign (rep q) : ℤ) : R) •
                ∑ σ ∈ SX, ((Equiv.Perm.sign σ : ℤ) : R) •
                  tabloidElem R lam (rep q * σ * t') := by
              refine Finset.sum_congr rfl fun q _ => ?_
              congr 1
              rw [Finset.sum_comm, ← Finset.sum_product']
              refine Finset.sum_nbij (fun p => p.1 * ρ p.2) ?_ ?_ ?_ ?_
              · rintro ⟨π₁, S⟩ hp
                rw [Finset.mem_product] at hp
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, fun b hbX => ?_⟩
                change π₁ (ρ S b) = b
                rw [(hρspec S hp.2).1 b hbX, (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).2 b hbX]
              · rintro ⟨π₁, S₁⟩ hp₁ ⟨π₂, S₂⟩ hp₂ heq
                rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
                have hmemSX : π₁ * ρ S₁ ∈ SX := by
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, fun b hbX => ?_⟩
                  change π₁ (ρ S₁ b) = b
                  rw [(hρspec S₁ hp₁.2).1 b hbX, (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁.1).1).2 b hbX]
                rcases hdecomp (π₁ * ρ S₁) hmemSX with ⟨p, _, huniq⟩
                have h1 := huniq (π₁, S₁) ⟨hp₁.1, hp₁.2, rfl⟩
                have h2 := huniq (π₂, S₂) ⟨hp₂.1, hp₂.2, heq⟩
                exact h1.trans h2.symm
              · intro σ hσ
                rcases hdecomp σ (Finset.mem_coe.mp hσ) with ⟨⟨π₁, S⟩, ⟨hπ₁, hS, heq⟩, _⟩
                exact ⟨(π₁, S), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hπ₁, hS⟩), heq.symm⟩
              · intro _ _; rfl
          _ = 0 := by
              refine Finset.sum_eq_zero fun q hq => ?_
              rw [hkill (rep q) (hrep_col q hq), smul_zero]
      -- Extract `polytabloid R lam t'` from `hgarnir`
      have hA_mem : A ∈ X.powersetCard A.card := Finset.mem_powersetCard.mpr ⟨hAX, rfl⟩
      rw [← Finset.add_sum_erase _ _ hA_mem, hρA, one_mul, map_one] at hgarnir
      simp only [Units.val_one, Int.cast_one, one_smul] at hgarnir
      have heq_t' : jamesElem R lam t' =
          - ∑ S ∈ (X.powersetCard A.card).erase A,
              ((Equiv.Perm.sign (ρ S) : ℤ) : R) • jamesElem R lam (ρ S * t') := by
        apply Subtype.ext
        simp only [Submodule.coe_neg, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        exact eq_neg_of_add_eq_zero_left hgarnir
      rw [heq_t']
      apply Submodule.neg_mem
      apply Submodule.sum_mem
      intro S hS
      apply Submodule.smul_mem
      rw [Finset.mem_erase] at hS
      -- Show `colWeight lam (ρ S * t') < colWeight lam t'`
      have hWlt : colWeight lam (ρ S * t') < W := by
        rw [← hW']
        have hρS := hρspec S hS.2
        -- Every element of `B` has strictly smaller `t'.symm`-entry than every element of `A`
        have hBA_lt : ∀ b ∈ B, ∀ a ∈ A, (t'.symm b).val < (t'.symm a).val := by
          intro b hb a ha
          simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and] at hb ha
          have h1 : t'.symm b ≤ t'.symm b₂ := by
            rcases eq_or_lt_of_le hb.2 with hr | hr
            · have : b = b₂ := (box_eq_iff lam b b₂).mpr ⟨hr.trans hrow12, hb.1.trans hcol12.symm⟩
              subst this; exact le_rfl
            · exact le_of_lt (hcolstd b b₂ (hb.1.trans hcol12.symm) (by omega))
          have h2 : t'.symm b₁ ≤ t'.symm a := by
            rcases eq_or_lt_of_le ha.2 with hr | hr
            · have : a = b₁ := (box_eq_iff lam a b₁).mpr ⟨hr.symm, ha.1⟩
              subst this; exact le_rfl
            · exact le_of_lt (hcolstd b₁ a ha.1.symm hr)
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdesc h2)
        -- Sum of entries in `S` is strictly less than sum of entries in `A`
        have hsum_lt : ∑ x ∈ S, (t'.symm x).val < ∑ x ∈ A, (t'.symm x).val := by
          have hSA_eq : (S \ A).card = (A \ S).card := by
            have h1 := Finset.card_sdiff_add_card_inter S A
            have h2 := Finset.card_sdiff_add_card_inter A S
            rw [Finset.inter_comm] at h2
            have hcard : S.card = A.card := (Finset.mem_powersetCard.mp hS.2).2
            omega
          have hne_SA : (S \ A).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            exact hS.1 (Finset.eq_of_subset_of_card_le hemp (le_of_eq (Finset.mem_powersetCard.mp hS.2).2.symm))
          have hsplitS : ∑ x ∈ S, (t'.symm x).val =
              (∑ x ∈ S \ A, (t'.symm x).val) + (∑ x ∈ S ∩ A, (t'.symm x).val) := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
          have hsplitA : ∑ x ∈ A, (t'.symm x).val =
              (∑ x ∈ A \ S, (t'.symm x).val) + (∑ x ∈ A ∩ S, (t'.symm x).val) := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A S), Finset.sdiff_union_inter]
          rw [hsplitS, hsplitA, Finset.inter_comm A S]
          have hstrict : ∑ x ∈ S \ A, (t'.symm x).val < ∑ x ∈ A \ S, (t'.symm x).val := by
            have hsubB : S \ A ⊆ B := fun x hx => by
              rw [Finset.mem_sdiff] at hx
              rcases Finset.mem_union.mp ((Finset.mem_powersetCard.mp hS.2).1 hx.1) with h | h
              · exact absurd h hx.2
              · exact h
            have hmax : ∀ x ∈ S \ A, (t'.symm x).val < (t'.symm b₁).val := fun x hx =>
              hBA_lt x (hsubB hx) b₁ (by simp [A, r, c])
            have hmin : ∀ x ∈ A \ S, (t'.symm b₁).val ≤ (t'.symm x).val := fun x hx => by
              have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
              have h2 : t'.symm b₁ ≤ t'.symm x := by
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hxA
                rcases eq_or_lt_of_le hxA.2 with hr | hr
                · have : x = b₁ := (box_eq_iff lam x b₁).mpr ⟨hr.symm, hxA.1⟩
                  subst this; exact le_rfl
                · exact le_of_lt (hcolstd b₁ x hxA.1.symm hr)
              exact h2
            calc ∑ x ∈ S \ A, (t'.symm x).val
                < ∑ _x ∈ S \ A, (t'.symm b₁).val := Finset.sum_lt_sum_of_nonempty hne_SA hmax
              _ = (S \ A).card * (t'.symm b₁).val := by simp
              _ = (A \ S).card * (t'.symm b₁).val := by rw [hSA_eq]
              _ = ∑ _x ∈ A \ S, (t'.symm b₁).val := by simp
              _ ≤ ∑ x ∈ A \ S, (t'.symm x).val := Finset.sum_le_sum hmin
          omega
        -- Compare `colWeight lam (ρ S * t')` and `colWeight lam t'` by reindexing via `b ↦ ρ S b`
        have hW_new : colWeight lam (ρ S * t') =
            ∑ b : Fin n, (t'.symm b).val * (n * n + 1) ^ (n - 1 - colOf lam (ρ S b)) := by
          unfold colWeight
          symm
          refine Finset.sum_nbij (fun b => ρ S b) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
          · intro x _ y _ h; exact (ρ S).injective h
          · intro b _; exact ⟨(ρ S).symm b, Finset.mem_coe.mpr (Finset.mem_univ _), by simp⟩
          · intro b _
            have hsymm : (ρ S * t').symm (ρ S b) = t'.symm b := by
              change (ρ S * t')⁻¹ (ρ S b) = t'⁻¹ b
              rw [mul_inv_rev]; simp
            rw [hsymm]
        rw [hW_new]
        unfold colWeight
        -- Split both sums into `X` and `Xᶜ`
        rw [← Finset.sum_add_sum_compl X, ← Finset.sum_add_sum_compl X]
        have hcompl : ∑ b ∈ Xᶜ, (t'.symm b).val * (n * n + 1) ^ (n - 1 - colOf lam (ρ S b)) =
            ∑ b ∈ Xᶜ, (t'.symm b).val * (n * n + 1) ^ (n - 1 - colOf lam b) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [hρS.1 b (Finset.mem_compl.mp hb)]
        rw [hcompl]
        apply Nat.add_lt_add_right
        -- On `X`, `colOf lam (ρ S b)` is `c` for `b ∈ S` and `c + 1` for `b ∈ X \ S`
        have hc_lt : c + 1 < n := by
          have := colOf_lt_n lam b₂; omega
        have hpow : (n * n + 1) ^ (n - 1 - c) = (n * n + 1) * (n * n + 1) ^ (n - 1 - (c + 1)) := by
          have hexp : n - 1 - c = (n - 1 - (c + 1)) + 1 := by omega
          rw [hexp, pow_succ']
        have hX_new : ∑ b ∈ X, (t'.symm b).val * (n * n + 1) ^ (n - 1 - colOf lam (ρ S b)) =
            (∑ b ∈ S, (t'.symm b).val) * (n * n + 1) ^ (n - 1 - c) +
            (∑ b ∈ X \ S, (t'.symm b).val) * (n * n + 1) ^ (n - 1 - (c + 1)) := by
          rw [← Finset.sum_sdiff (Finset.mem_powersetCard.mp hS.2).1, add_comm,
            Finset.sum_mul, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun b hb => ?_
            have hmemA : ρ S b ∈ A := (hρS.2 b).mp hb
            rw [(Finset.mem_filter.mp hmemA).2.1]
          · refine Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.mem_sdiff] at hb
            have hnotA : ρ S b ∉ A := fun h => hb.2 ((hρS.2 b).mpr h)
            have hmemX : ρ S b ∈ X := by
              by_contra hnot
              have h1 := hρS.1 (ρ S b) hnot
              have hfix : ρ S b = b := (ρ S).injective h1
              exact hnot (hfix.symm ▸ hb.1)
            have hmemB : ρ S b ∈ B := by
              rcases Finset.mem_union.mp hmemX with h | h
              · exact absurd h hnotA
              · exact h
            rw [(Finset.mem_filter.mp hmemB).2.1]
        have hX_old : ∑ b ∈ X, (t'.symm b).val * (n * n + 1) ^ (n - 1 - colOf lam b) =
            (∑ b ∈ A, (t'.symm b).val) * (n * n + 1) ^ (n - 1 - c) +
            (∑ b ∈ B, (t'.symm b).val) * (n * n + 1) ^ (n - 1 - (c + 1)) := by
          rw [Finset.sum_union hAB_disj, Finset.sum_mul, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun b hb => ?_
            rw [(Finset.mem_filter.mp hb).2.1]
          · refine Finset.sum_congr rfl fun b hb => ?_
            rw [(Finset.mem_filter.mp hb).2.1]
        rw [hX_new, hX_old, hpow]
        have hbound_XS : ∑ b ∈ X \ S, (t'.symm b).val ≤ n * n := by
          calc ∑ b ∈ X \ S, (t'.symm b).val
              ≤ ∑ _b ∈ X \ S, n := Finset.sum_le_sum fun b _ => le_of_lt (t'.symm b).isLt
            _ = (X \ S).card * n := by simp
            _ ≤ n * n := Nat.mul_le_mul_right n (by
                have := Finset.card_le_univ (X \ S); simpa using this)
        set P := (n * n + 1) ^ (n - 1 - (c + 1))
        have hPpos : 0 < P := pow_pos (by omega) _
        have h1 : (∑ b ∈ S, (t'.symm b).val) * ((n * n + 1) * P) +
            (∑ b ∈ X \ S, (t'.symm b).val) * P <
            ((∑ b ∈ S, (t'.symm b).val) + 1) * ((n * n + 1) * P) := by
          have : (∑ b ∈ X \ S, (t'.symm b).val) * P < (n * n + 1) * P :=
            Nat.mul_lt_mul_of_pos_right (by omega) hPpos
          calc (∑ b ∈ S, (t'.symm b).val) * ((n * n + 1) * P) +
                (∑ b ∈ X \ S, (t'.symm b).val) * P
              < (∑ b ∈ S, (t'.symm b).val) * ((n * n + 1) * P) + (n * n + 1) * P :=
                Nat.add_lt_add_left this _
            _ = ((∑ b ∈ S, (t'.symm b).val) + 1) * ((n * n + 1) * P) := by ring
        have h2 : ((∑ b ∈ S, (t'.symm b).val) + 1) * ((n * n + 1) * P) ≤
            (∑ b ∈ A, (t'.symm b).val) * ((n * n + 1) * P) +
            (∑ b ∈ B, (t'.symm b).val) * P := by
          have hleA : (∑ b ∈ S, (t'.symm b).val) + 1 ≤ ∑ b ∈ A, (t'.symm b).val := hsum_lt
          calc ((∑ b ∈ S, (t'.symm b).val) + 1) * ((n * n + 1) * P)
              ≤ (∑ b ∈ A, (t'.symm b).val) * ((n * n + 1) * P) :=
                Nat.mul_le_mul_right _ hleA
            _ ≤ _ := Nat.le_add_right _ _
        exact lt_of_lt_of_le h1 h2
      exact ih (colWeight lam (ρ S * t')) hWlt (ρ S * t') rfl


/-! ### Section 7: Mathas's Row Garnir Straightening (`mathasSpecht_span_std`) -/

private def rowWeight {n : ℕ} (lam : Partition n) (t : Equiv.Perm (Fin n)) : ℕ :=
  ∑ b : Fin n, (t.symm b).val * (n * n + 1) ^ (n - 1 - rowOf lam b)

private lemma rowWeight_rowStab {n : ℕ} (lam : Partition n)
    {σ t : Equiv.Perm (Fin n)} (hσ : σ ∈ rowStab lam) :
    rowWeight lam (σ * t) = rowWeight lam t := by
  unfold rowWeight
  refine Finset.sum_nbij (fun b => σ⁻¹ b) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => σ⁻¹.injective h)
    (fun b _ => ⟨σ b, Finset.mem_univ _, by simp⟩) ?_
  intro b _
  have hrow : rowOf lam (σ⁻¹ b) = rowOf lam b := (mem_rowStab lam σ⁻¹).mp (inv_mem_rowStab lam hσ) b
  have hsymm : (σ * t).symm b = t.symm (σ⁻¹ b) := by
    simp [Equiv.Perm.mul_def]
  rw [hrow, hsymm]

private lemma exists_adj_col_descent {n : ℕ} (lam : Partition n) {t : Equiv.Perm (Fin n)}
    (hnot : ¬ IsColStandard lam t) :
    ∃ (r c : ℕ) (hr : r + 1 < lam.parts.length), c < lam.parts[r + 1]'hr ∧
      ∃ b₁ b₂ : Fin n, rowOf lam b₁ = r ∧ colOf lam b₁ = c ∧
        rowOf lam b₂ = r + 1 ∧ colOf lam b₂ = c ∧ t.symm b₂ < t.symm b₁ := by
  unfold IsColStandard at hnot
  push Not at hnot
  rcases hnot with ⟨b₁, b₂, hcol, hrow_lt, hle⟩
  have hne : b₁ ≠ b₂ := fun h => by subst h; exact lt_irrefl _ hrow_lt
  have hlt : t.symm b₂ < t.symm b₁ := lt_of_le_of_ne hle (fun h => hne (t.symm.injective h.symm))
  have hr₂ : rowOf lam b₂ < lam.parts.length := rowOf_lt lam b₂
  have hc₂ : colOf lam b₂ < lam.parts[rowOf lam b₂]'hr₂ := colOf_lt lam b₂
  set c := colOf lam b₁
  have hc₂' : c < lam.parts[rowOf lam b₂]'hr₂ := hcol ▸ hc₂
  have haux : ∀ k : ℕ, 1 ≤ k → ∀ (r₁ : ℕ) (hrk : r₁ + k < lam.parts.length),
      c < lam.parts[r₁ + k]'hrk →
      ∀ x y : Fin n, rowOf lam x = r₁ → colOf lam x = c →
        rowOf lam y = r₁ + k → colOf lam y = c → t.symm y < t.symm x →
      ∃ (r : ℕ) (hr : r + 1 < lam.parts.length), c < lam.parts[r + 1]'hr ∧
        ∃ u v : Fin n, rowOf lam u = r ∧ colOf lam u = c ∧
          rowOf lam v = r + 1 ∧ colOf lam v = c ∧ t.symm v < t.symm u := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k' ih =>
      intro _ r₁ hrk hck x y hrx hcx hry hcy hxy
      by_cases hk0 : k' = 0
      · subst hk0
        exact ⟨r₁, hrk, hck, x, y, hrx, hcx, hry, hcy, hxy⟩
      · have hrm : r₁ + 1 < lam.parts.length := by omega
        have hcm : c < lam.parts[r₁ + 1]'hrm :=
          lt_of_lt_of_le hck (partition_parts_anti lam hrm hrk (by omega))
        rcases box_exists lam hrm hcm with ⟨m, hrm_eq, hcm_eq⟩
        by_cases hxm : t.symm m < t.symm x
        · exact ⟨r₁, hrm, hcm, x, m, hrx, hcx, hrm_eq, hcm_eq, hxm⟩
        · have hym : t.symm y < t.symm m := lt_of_lt_of_le hxy (not_lt.mp hxm)
          exact ih (by omega) (r₁ + 1) (by omega) (by convert hck using 2; omega) m y
            hrm_eq hcm_eq (by omega) hcy hym
  rcases haux (rowOf lam b₂ - rowOf lam b₁) (by omega) (rowOf lam b₁) (by omega)
    (by convert hc₂' using 2; omega) b₁ b₂ rfl rfl (by omega) hcol.symm hlt with
    ⟨r, hr, hc, u, v, hu1, hu2, hv1, hv2, huv⟩
  exact ⟨r, c, hr, hc, u, v, hu1, hu2, hv1, hv2, huv⟩

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: l => if a ≤ x then x :: a :: l else a :: insertDesc x l

private def insertIdx (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => if a ≤ x then 0 else 1 + insertIdx x l

private lemma insertDesc_sum (x : ℕ) (l : List ℕ) : (insertDesc x l).sum = x + l.sum := by
  induction l with
  | nil => simp [insertDesc]
  | cons a l ih =>
    simp only [insertDesc]
    split_ifs
    · simp [List.sum_cons]
    · simp [List.sum_cons, ih]; omega

private lemma insertDesc_length (x : ℕ) (l : List ℕ) : (insertDesc x l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertDesc]
  | cons a l ih =>
    simp only [insertDesc]
    split_ifs
    · simp
    · simp [ih]

private lemma insertIdx_le_length (x : ℕ) (l : List ℕ) : insertIdx x l ≤ l.length := by
  induction l with
  | nil => simp [insertIdx]
  | cons a l ih =>
    simp only [insertIdx]
    split_ifs
    · simp
    · simp; omega

private lemma insertDesc_mem (x : ℕ) (l : List ℕ) (y : ℕ) :
    y ∈ insertDesc x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertDesc]
  | cons a l ih =>
    simp only [insertDesc]
    split_ifs
    · simp
    · simp [ih]; tauto

private lemma insertDesc_sorted (x : ℕ) {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (insertDesc x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insertDesc]
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    simp only [insertDesc]
    split_ifs with hax
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyl
      · exact hax
      · exact le_trans (hl.1 y hyl) hax
    · rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro y hy
      rcases (insertDesc_mem x l y).mp hy with rfl | hyl
      · omega
      · exact hl.1 y hyl

private lemma insertDesc_getElem_eq (x : ℕ) (l : List ℕ) :
    (insertDesc x l)[insertIdx x l]'(by rw [insertDesc_length]; have := insertIdx_le_length x l; omega) = x := by
  induction l with
  | nil => simp [insertDesc, insertIdx]
  | cons a l ih =>
    simp only [insertDesc, insertIdx]
    split_ifs
    · rfl
    · have hadd : 1 + insertIdx x l = insertIdx x l + 1 := Nat.add_comm _ _
      simp only [hadd, List.getElem_cons_succ]
      exact ih

private lemma insertDesc_getElem_lt (x : ℕ) (l : List ℕ) {i : ℕ} (hi : i < insertIdx x l) :
    (insertDesc x l)[i]'(by rw [insertDesc_length]; have := insertIdx_le_length x l; omega) =
    l[i]'(by have := insertIdx_le_length x l; omega) := by
  induction l generalizing i with
  | nil => simp [insertIdx] at hi
  | cons a l ih =>
    simp only [insertIdx] at hi
    simp only [insertDesc]
    split_ifs at hi ⊢
    · omega
    · cases i with
      | zero => rfl
      | succ i' => simpa using ih (by omega)

private lemma insertDesc_getElem_ge (x : ℕ) (l : List ℕ) {i : ℕ}
    (hge : insertIdx x l ≤ i) (hi : i < l.length) :
    (insertDesc x l)[i + 1]'(by rw [insertDesc_length]; omega) = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    simp only [insertIdx] at hge
    simp only [insertDesc]
    split_ifs at hge ⊢
    · rfl
    · cases i with
      | zero => omega
      | succ i' => simpa using ih (by omega) (by simpa using hi)

private lemma take_sum_le_cons_take_sum {a : ℕ} {l : List ℕ}
    (ha : ∀ y ∈ l, y ≤ a) (k : ℕ) :
    (l.take k).sum ≤ ((a :: l).take k).sum := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [List.take_succ_cons, List.sum_cons]
    by_cases hm : m < l.length
    · rw [list_take_succ_sum l hm]
      have hmem : l[m]'hm ∈ l := List.getElem_mem hm
      have hle := ha _ hmem
      omega
    · rw [list_take_ge_sum l (by omega), list_take_ge_sum l (by omega)]
      omega

private lemma take_sum_le_insertDesc_take_sum (x : ℕ) {l : List ℕ}
    (hl : l.Pairwise (· ≥ ·)) (k : ℕ) :
    (l.take k).sum ≤ ((insertDesc x l).take k).sum := by
  induction l generalizing k with
  | nil => simp [insertDesc]
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    cases k with
    | zero => simp
    | succ m =>
      simp only [insertDesc]
      split_ifs with hax
      · simp only [List.take_succ_cons, List.sum_cons]
        have h1 : (l.take m).sum ≤ ((a :: l).take m).sum := take_sum_le_cons_take_sum hl.1 m
        omega
      · simp only [List.take_succ_cons, List.sum_cons]
        have h1 := ih hl.2 m
        omega

private lemma add_take_sum_le_insertDesc_take_succ (x : ℕ) (l : List ℕ) (m : ℕ) :
    x + (l.take m).sum ≤ ((insertDesc x l).take (m + 1)).sum := by
  induction l generalizing m with
  | nil => simp [insertDesc]
  | cons a l ih =>
    simp only [insertDesc]
    split_ifs with hax
    · simp [List.take_succ_cons, List.sum_cons]
    · cases m with
      | zero => simp [List.take_succ_cons, List.sum_cons]; omega
      | succ m' =>
        simp only [List.take_succ_cons, List.sum_cons]
        have h1 := ih m'
        omega

private lemma sum_right_invariant_mem_dominanceIdeal {R : Type*} [CommRing R] {n : ℕ}
    {lam μ : Partition n} (hdom : μ.dominates lam) (hne : μ ≠ lam)
    (w t' : Equiv.Perm (Fin n)) (S : Finset (Equiv.Perm (Fin n)))
    (hinv : ∀ σ ∈ S, ∀ u ∈ rowStab μ, σ * (w⁻¹ * u * w) ∈ S) :
    (∑ σ ∈ S, MonoidAlgebra.single (σ * t') (1 : R)) ∈ dominanceIdeal R lam := by
  classical
  have haux : ∀ m : ℕ, ∀ S : Finset (Equiv.Perm (Fin n)), S.card = m →
      (∀ σ ∈ S, ∀ u ∈ rowStab μ, σ * (w⁻¹ * u * w) ∈ S) →
      (∑ σ ∈ S, MonoidAlgebra.single (σ * t') (1 : R)) ∈ dominanceIdeal R lam := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro S hcard hSinv
      by_cases hemp : S = ∅
      · subst hemp; simp
      · obtain ⟨σ₀, hσ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let C : Finset (Equiv.Perm (Fin n)) :=
          (rowStab μ).image (fun u => σ₀ * (w⁻¹ * u * w))
        have hCS : C ⊆ S := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact hSinv σ₀ hσ₀ u hu
        have hσ₀C : σ₀ ∈ C := Finset.mem_image.mpr ⟨1, one_mem_rowStab μ, by simp⟩
        have hCsum : (∑ σ ∈ C, MonoidAlgebra.single (σ * t') (1 : R)) =
            MonoidAlgebra.single (σ₀ * w⁻¹) (1 : R) * rowSymm R μ *
              MonoidAlgebra.single (w * t') (1 : R) := by
          unfold rowSymm
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_nbij (fun x => w * (σ₀⁻¹ * x) * w⁻¹) ?_ ?_ ?_ ?_
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            have : w * (σ₀⁻¹ * (σ₀ * (w⁻¹ * u * w))) * w⁻¹ = u := by simp [mul_assoc]
            rw [this]
            exact hu
          · intro x₁ _ x₂ _ h
            have h1 : σ₀⁻¹ * x₁ = σ₀⁻¹ * x₂ := by
              have h' := congrArg (fun z => w⁻¹ * z * w) h
              simpa [mul_assoc] using h'
            exact mul_left_cancel h1
          · intro u hu
            refine ⟨σ₀ * (w⁻¹ * u * w), Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
            simp [mul_assoc]
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            have hu_eq : w * (σ₀⁻¹ * (σ₀ * (w⁻¹ * u * w))) * w⁻¹ = u := by simp [mul_assoc]
            rw [hu_eq, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
            simp [mul_assoc]
        have hCmem : (∑ σ ∈ C, MonoidAlgebra.single (σ * t') (1 : R)) ∈ dominanceIdeal R lam := by
          rw [hCsum]
          exact Submodule.subset_span ⟨μ, σ₀ * w⁻¹, w * t', hdom, hne, rfl⟩
        have hSdiff_inv : ∀ σ ∈ S \ C, ∀ u ∈ rowStab μ, σ * (w⁻¹ * u * w) ∈ S \ C := by
          intro σ hσ u hu
          rw [Finset.mem_sdiff] at hσ ⊢
          refine ⟨hSinv σ hσ.1 u hu, ?_⟩
          intro hmemC
          rcases Finset.mem_image.mp hmemC with ⟨v, hv, hveq⟩
          apply hσ.2
          refine Finset.mem_image.mpr ⟨v * u⁻¹, mul_mem_rowStab μ hv (inv_mem_rowStab μ hu), ?_⟩
          have : σ₀ * (w⁻¹ * (v * u⁻¹) * w) = σ₀ * (w⁻¹ * v * w) * (w⁻¹ * u * w)⁻¹ := by simp [mul_assoc]
          rw [this, hveq]
          simp [mul_assoc]
        have hcard_lt : (S \ C).card < m := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hCS ⟨σ₀, hσ₀C⟩)
        have hrest : (∑ σ ∈ S \ C, MonoidAlgebra.single (σ * t') (1 : R)) ∈ dominanceIdeal R lam :=
          ih (S \ C).card hcard_lt (S \ C) rfl hSdiff_inv
        have hsplit : (∑ σ ∈ S, MonoidAlgebra.single (σ * t') (1 : R)) =
            (∑ σ ∈ S \ C, MonoidAlgebra.single (σ * t') (1 : R)) +
            (∑ σ ∈ C, MonoidAlgebra.single (σ * t') (1 : R)) := by
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCS]
        rw [hsplit]
        exact Submodule.add_mem _ hrest hCmem
  exact haux S.card S rfl hinv

private lemma sum_powerset_neg_one_pow {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (D : Finset α) :
    (∑ s ∈ D.powerset, (-1 : R) ^ s.card) = if D = ∅ then 1 else 0 := by
  induction D using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [if_neg hne, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h2 : ∑ x ∈ s.powerset, (-1 : R) ^ (insert a x).card =
            - ∑ x ∈ s.powerset, (-1 : R) ^ x.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ, mul_neg_one]
        rw [h2, add_neg_cancel]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun t => t.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))

private lemma card_row_eq {n : ℕ} (nu : Partition n) (k : ℕ) (hk : k < nu.parts.length) :
    (Finset.univ.filter (fun b : Fin n => rowOf nu b = k)).card = nu.parts[k]'hk := by
  rw [← Finset.card_range (nu.parts[k]'hk)]
  refine Finset.card_nbij (fun b => colOf nu b) ?_ ?_ ?_
  · intro b hb
    have hbr := (Finset.mem_filter.mp hb).2
    have hbc := colOf_lt nu b
    simp only [hbr] at hbc
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hbc)
  · intro x hx y hy hxy
    exact (box_eq_iff nu x y).mpr ⟨(Finset.mem_filter.mp hx).2.trans
      (Finset.mem_filter.mp hy).2.symm, hxy⟩
  · intro j hj
    rcases box_exists nu hk (Finset.mem_range.mp (Finset.mem_coe.mp hj)) with ⟨b, hbr, hbc⟩
    exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr⟩), hbc⟩

private lemma row_garnir_dom_mem {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n)
    (t' : Equiv.Perm (Fin n)) (r c : ℕ) (hr1 : r + 1 < lam.parts.length)
    (hc1 : c < lam.parts[r + 1]'hr1) (L' : Finset (Fin n))
    (hL'sub : L' ⊆ Finset.univ.filter (fun b => rowOf lam b = r ∧ colOf lam b < c)) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        (∀ b : Fin n, rowOf lam b ≠ r ∧ rowOf lam b ≠ r + 1 → rowOf lam (σ b) = rowOf lam b) ∧
        (∀ b ∈ L' ∪ Finset.univ.filter (fun b => rowOf lam b = r + 1 ∧ c < colOf lam b),
          rowOf lam (σ b) = r + 1)),
      MonoidAlgebra.single (σ * t') (1 : R)) ∈ dominanceIdeal R lam := by
  classical
  have hr0 : r < lam.parts.length := by omega
  have hc0 : c < lam.parts[r]'hr0 :=
    lt_of_lt_of_le hc1 (partition_parts_anti lam hr0 hr1 (by omega))
  let L : Finset (Fin n) := Finset.univ.filter (fun b => rowOf lam b = r ∧ colOf lam b < c)
  let A : Finset (Fin n) := Finset.univ.filter (fun b => rowOf lam b = r ∧ c ≤ colOf lam b)
  let B : Finset (Fin n) := Finset.univ.filter (fun b => rowOf lam b = r + 1 ∧ colOf lam b ≤ c)
  let U : Finset (Fin n) := Finset.univ.filter (fun b => rowOf lam b = r + 1 ∧ c < colOf lam b)
  let X : Finset (Fin n) := A ∪ B
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b hbA hbB
    have h1 := (Finset.mem_filter.mp hbA).2.1
    have h2 := (Finset.mem_filter.mp hbB).2.1
    omega
  have hcard_L : L.card = c := by
    rw [← Finset.card_range c]
    refine Finset.card_nbij (fun b => colOf lam b) ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hb).2.2)
    · intro x hx y hy hxy
      exact (box_eq_iff lam x y).mpr ⟨(Finset.mem_filter.mp hx).2.1.trans
        (Finset.mem_filter.mp hy).2.1.symm, hxy⟩
    · intro j hj
      have hjlt : j < c := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      rcases box_exists lam hr0 (lt_trans hjlt hc0) with ⟨b, hbr, hbc⟩
      exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, hbc ▸ hjlt⟩), hbc⟩
  have hcard_A : A.card = lam.parts[r]'hr0 - c := by
    rw [← Finset.card_range (lam.parts[r]'hr0 - c)]
    refine Finset.card_nbij (fun b => colOf lam b - c) ?_ ?_ ?_
    · intro b hb
      have hbr := (Finset.mem_filter.mp hb).2.1
      have hbc := colOf_lt lam b
      simp only [hbr] at hbc
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
    · intro x hx y hy hxy
      have hxr := (Finset.mem_filter.mp hx).2.1
      have hxc := (Finset.mem_filter.mp hx).2.2
      have hyr := (Finset.mem_filter.mp hy).2.1
      have hyc := (Finset.mem_filter.mp hy).2.2
      dsimp only at hxy
      exact (box_eq_iff lam x y).mpr ⟨hxr.trans hyr.symm, by omega⟩
    · intro j hj
      have hjlt : j < lam.parts[r]'hr0 - c := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      rcases box_exists lam hr0 (by omega : j + c < lam.parts[r]'hr0) with ⟨b, hbr, hbc⟩
      exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, by omega⟩), by dsimp only; omega⟩
  have hcard_B : B.card = c + 1 := by
    rw [← Finset.card_range (c + 1)]
    refine Finset.card_nbij (fun b => colOf lam b) ?_ ?_ ?_
    · intro b hb
      have hbc := (Finset.mem_filter.mp hb).2.2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
    · intro x hx y hy hxy
      exact (box_eq_iff lam x y).mpr ⟨(Finset.mem_filter.mp hx).2.1.trans
        (Finset.mem_filter.mp hy).2.1.symm, hxy⟩
    · intro j hj
      have hjlt : j < c + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      rcases box_exists lam hr1 (by omega : j < lam.parts[r + 1]'hr1) with ⟨b, hbr, hbc⟩
      exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, by omega⟩), hbc⟩
  have hcard_U : U.card = lam.parts[r + 1]'hr1 - (c + 1) := by
    rw [← Finset.card_range (lam.parts[r + 1]'hr1 - (c + 1))]
    refine Finset.card_nbij (fun b => colOf lam b - (c + 1)) ?_ ?_ ?_
    · intro b hb
      have hbr := (Finset.mem_filter.mp hb).2.1
      have hbc_gt := (Finset.mem_filter.mp hb).2.2
      have hbc := colOf_lt lam b
      simp only [hbr] at hbc
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
    · intro x hx y hy hxy
      have hxr := (Finset.mem_filter.mp hx).2.1
      have hxc := (Finset.mem_filter.mp hx).2.2
      have hyr := (Finset.mem_filter.mp hy).2.1
      have hyc := (Finset.mem_filter.mp hy).2.2
      dsimp only at hxy
      exact (box_eq_iff lam x y).mpr ⟨hxr.trans hyr.symm, by omega⟩
    · intro j hj
      have hjlt : j < lam.parts[r + 1]'hr1 - (c + 1) := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      rcases box_exists lam hr1 (by omega : j + (c + 1) < lam.parts[r + 1]'hr1) with ⟨b, hbr, hbc⟩
      exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, by omega⟩), by dsimp only; omega⟩
  have hcard_X : X.card = lam.parts[r]'hr0 + 1 := by
    rw [Finset.card_union_of_disjoint hdisj_AB, hcard_A, hcard_B]; omega
  let X' : Finset (Fin n) := (L \ L') ∪ X
  let Y' : Finset (Fin n) := L' ∪ U
  have hdisj_LL' : Disjoint (L \ L') X := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb1).1).2
    rcases Finset.mem_union.mp hb2 with hA | hB
    · have h2 := (Finset.mem_filter.mp hA).2; omega
    · have h2 := (Finset.mem_filter.mp hB).2; omega
  have hdisj_L'U : Disjoint L' U := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have h1 := (Finset.mem_filter.mp (hL'sub hb1)).2.1
    have h2 := (Finset.mem_filter.mp hb2).2.1
    omega
  have hdisj_XY' : Disjoint X' Y' := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rcases Finset.mem_union.mp hb1 with hLL' | hX
    · rcases Finset.mem_union.mp hb2 with hL'b | hUb
      · exact (Finset.mem_sdiff.mp hLL').2 hL'b
      · have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hLL').1).2.1
        have h2 := (Finset.mem_filter.mp hUb).2.1
        omega
    · rcases Finset.mem_union.mp hb2 with hL'b | hUb
      · have h1 := (Finset.mem_filter.mp (hL'sub hL'b)).2
        rcases Finset.mem_union.mp hX with hA | hB
        · have h2 := (Finset.mem_filter.mp hA).2; omega
        · have h2 := (Finset.mem_filter.mp hB).2; omega
      · have h1 := (Finset.mem_filter.mp hUb).2
        rcases Finset.mem_union.mp hX with hA | hB
        · have h2 := (Finset.mem_filter.mp hA).2; omega
        · have h2 := (Finset.mem_filter.mp hB).2; omega
  have hcard_X' : X'.card = (c - L'.card) + (lam.parts[r]'hr0 + 1) := by
    rw [Finset.card_union_of_disjoint hdisj_LL', Finset.card_sdiff,
      Finset.inter_eq_left.mpr hL'sub, hcard_L, hcard_X]
  have hcard_Y' : Y'.card = L'.card + (lam.parts[r + 1]'hr1 - (c + 1)) := by
    rw [Finset.card_union_of_disjoint hdisj_L'U, hcard_U]
  have hL'_le_c : L'.card ≤ c := hcard_L ▸ Finset.card_le_card hL'sub
  have hX'_gt : lam.parts[r]'hr0 < X'.card := by omega
  have hXY'_sum : X'.card + Y'.card = lam.parts[r]'hr0 + lam.parts[r + 1]'hr1 := by omega
  have hY'_lt : Y'.card < lam.parts[r + 1]'hr1 := by omega
  have hXY'_mem : ∀ b : Fin n, b ∈ X' ∨ b ∈ Y' ↔ rowOf lam b = r ∨ rowOf lam b = r + 1 := by
    intro b
    constructor
    · intro h
      rcases h with hX' | hY'
      · rcases Finset.mem_union.mp hX' with h1 | h2
        · exact Or.inl (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.1
        · rcases Finset.mem_union.mp h2 with hA | hB
          · exact Or.inl (Finset.mem_filter.mp hA).2.1
          · exact Or.inr (Finset.mem_filter.mp hB).2.1
      · rcases Finset.mem_union.mp hY' with h1 | h2
        · exact Or.inl (Finset.mem_filter.mp (hL'sub h1)).2.1
        · exact Or.inr (Finset.mem_filter.mp h2).2.1
    · intro h
      rcases h with hbr | hbr1
      · by_cases hbc : colOf lam b < c
        · have hbL : b ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, hbc⟩
          by_cases hbL' : b ∈ L'
          · exact Or.inr (Finset.mem_union_left _ hbL')
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbL, hbL'⟩))
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, by omega⟩)))
      · by_cases hbc : colOf lam b ≤ c
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr1, hbc⟩)))
        · exact Or.inr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr1, by omega⟩))
  -- Construct strictly dominating partition μ
  let pre := lam.parts.take r
  let post := lam.parts.drop (r + 2)
  let head := insertDesc X'.card pre
  let tail := if Y'.card = 0 then post else insertDesc Y'.card post
  have hpre_len : pre.length = r := by simp [pre]; omega
  have hpost_len : post.length = lam.parts.length - (r + 2) := by simp [post]
  have hhead_len : head.length = r + 1 := by rw [insertDesc_length, hpre_len]
  have hlam_split : lam.parts = pre ++ [lam.parts[r]'hr0, lam.parts[r + 1]'hr1] ++ post := by
    have h1 : lam.parts = lam.parts.take (r + 2) ++ post :=
      (List.take_append_drop (r + 2) lam.parts).symm
    have h2 : lam.parts.take (r + 2) = pre ++ [lam.parts[r]'hr0, lam.parts[r + 1]'hr1] := by
      have ha : lam.parts.take (r + 2) = lam.parts.take (r + 1) ++ [lam.parts[r + 1]'hr1] :=
        List.take_succ_eq_append_getElem hr1
      have hb : lam.parts.take (r + 1) = lam.parts.take r ++ [lam.parts[r]'hr0] :=
        List.take_succ_eq_append_getElem hr0
      rw [ha, hb, List.append_assoc]
      rfl
    exact h1.trans (congrArg (· ++ post) h2)
  have hpre_sorted : pre.Pairwise (· ≥ ·) := lam.sorted.take
  have hpost_sorted : post.Pairwise (· ≥ ·) := lam.sorted.drop
  have hpre_ge : ∀ p ∈ pre, lam.parts[r]'hr0 ≤ p := by
    intro p hp
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
    have hir : i < r := by rw [hpre_len] at hi; exact hi
    rw [List.getElem_take]
    exact partition_parts_anti lam (by omega) hr0 (by omega)
  have hpost_le : ∀ p ∈ post, p ≤ lam.parts[r + 1]'hr1 := by
    intro p hp
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
    rw [List.getElem_drop]
    exact partition_parts_anti lam hr1 (by rw [hpost_len] at hi; omega) (by omega)
  have hμ_parts_pos : ∀ p ∈ head ++ tail, 0 < p := by
    intro p hp
    rcases List.mem_append.mp hp with hpH | hpT
    · rcases (insertDesc_mem X'.card pre p).mp hpH with rfl | hpPre
      · omega
      · exact lam.pos p (List.mem_of_mem_take hpPre)
    · by_cases hY0 : Y'.card = 0
      · simp only [tail, hY0, ↓reduceIte] at hpT
        exact lam.pos p (List.mem_of_mem_drop hpT)
      · simp only [tail, hY0, ↓reduceIte] at hpT
        rcases (insertDesc_mem Y'.card post p).mp hpT with rfl | hpPost
        · omega
        · exact lam.pos p (List.mem_of_mem_drop hpPost)
  have hμ_parts_sorted : (head ++ tail).Pairwise (· ≥ ·) := by
    rw [List.pairwise_append]
    refine ⟨insertDesc_sorted X'.card hpre_sorted, ?_, ?_⟩
    · by_cases hY0 : Y'.card = 0
      · simp only [tail, hY0, ↓reduceIte]; exact hpost_sorted
      · simp only [tail, hY0, ↓reduceIte]; exact insertDesc_sorted Y'.card hpost_sorted
    · intro a ha b hb
      have ha_ge : lam.parts[r]'hr0 ≤ a := by
        rcases (insertDesc_mem X'.card pre a).mp ha with rfl | haPre
        · omega
        · exact hpre_ge a haPre
      have hb_le : b ≤ lam.parts[r + 1]'hr1 := by
        by_cases hY0 : Y'.card = 0
        · simp only [tail, hY0, ↓reduceIte] at hb; exact hpost_le b hb
        · simp only [tail, hY0, ↓reduceIte] at hb
          rcases (insertDesc_mem Y'.card post b).mp hb with rfl | hbPost
          · omega
          · exact hpost_le b hbPost
      have hr_ge : lam.parts[r + 1]'hr1 ≤ lam.parts[r]'hr0 :=
        partition_parts_anti lam hr0 hr1 (by omega)
      omega
  have hμ_parts_sum : (head ++ tail).sum = n := by
    have hlam_sum : pre.sum + (lam.parts[r]'hr0 + lam.parts[r + 1]'hr1) + post.sum = n := by
      have := lam.sum_eq
      rw [hlam_split] at this
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero] at this
      omega
    rw [List.sum_append, insertDesc_sum]
    by_cases hY0 : Y'.card = 0
    · simp only [tail, hY0, ↓reduceIte]; omega
    · simp only [tail, hY0, ↓reduceIte, insertDesc_sum]; omega
  let μ : Partition n := ⟨head ++ tail, hμ_parts_pos, hμ_parts_sorted, hμ_parts_sum⟩
  have hμ_dom : μ.dominates lam := by
    intro k
    by_cases hk : k ≤ r
    · have h1 : μ.parts.take k = head.take k := by
        change (head ++ tail).take k = head.take k
        rw [List.take_append_of_le_length (by rw [hhead_len]; omega)]
      have h2 : lam.parts.take k = pre.take k := by
        simp [pre, List.take_take, Nat.min_eq_left hk]
      rw [h1, h2]
      exact take_sum_le_insertDesc_take_sum X'.card hpre_sorted k
    · by_cases hkr1 : k = r + 1
      · subst hkr1
        have h1 : μ.parts.take (r + 1) = head := by
          change (head ++ tail).take (r + 1) = head
          rw [List.take_append_of_le_length (by rw [hhead_len]),
            List.take_of_length_le (by rw [hhead_len])]
        rw [h1, insertDesc_sum, list_take_succ_sum lam.parts hr0]
        change (lam.parts.take r).sum + lam.parts[r]'hr0 ≤ X'.card + (lam.parts.take r).sum
        omega
      · have h1 : (μ.parts.take k).sum = head.sum + (tail.take (k - (r + 1))).sum := by
          change ((head ++ tail).take k).sum = _
          rw [List.take_append, List.sum_append,
            List.take_of_length_le (by rw [hhead_len]; omega), hhead_len]
        have h2 : (lam.parts.take k).sum =
            pre.sum + lam.parts[r]'hr0 + lam.parts[r + 1]'hr1 +
            (post.take (k - (r + 2))).sum := by
          have hsplitk : lam.parts.take k =
              (pre ++ [lam.parts[r]'hr0, lam.parts[r + 1]'hr1]) ++ post.take (k - (r + 2)) := by
            conv_lhs => rw [hlam_split]
            rw [List.take_append, List.take_of_length_le]
            · simp [hpre_len]
            · simp [hpre_len]; omega
          rw [hsplitk, List.sum_append, List.sum_append]
          simp only [List.sum_cons, List.sum_nil, add_zero]
          omega
        rw [h1, h2, insertDesc_sum]
        by_cases hY0 : Y'.card = 0
        · simp only [tail, hY0, ↓reduceIte]
          have hmono := list_take_sum_mono post (show k - (r + 2) ≤ k - (r + 1) by omega)
          omega
        · simp only [tail, hY0, ↓reduceIte]
          have hsub : k - (r + 1) = (k - (r + 2)) + 1 := by omega
          rw [hsub]
          have h3 := add_take_sum_le_insertDesc_take_succ Y'.card post (k - (r + 2))
          omega
  have hμ_ne : μ ≠ lam := by
    intro heq
    have hsum_eq : (μ.parts.take (r + 1)).sum = (lam.parts.take (r + 1)).sum := by rw [heq]
    have h1 : μ.parts.take (r + 1) = head := by
      change (head ++ tail).take (r + 1) = head
      rw [List.take_append_of_le_length (by rw [hhead_len]),
        List.take_of_length_le (by rw [hhead_len])]
    rw [h1, insertDesc_sum, list_take_succ_sum lam.parts hr0] at hsum_eq
    change X'.card + (lam.parts.take r).sum = (lam.parts.take r).sum + lam.parts[r]'hr0 at hsum_eq
    omega
  -- Build w : Equiv.Perm (Fin n) via targetRow
  let idxX := insertIdx X'.card pre
  let idxY_rel := insertIdx Y'.card post
  have hidxX_le : idxX ≤ r := hpre_len ▸ insertIdx_le_length X'.card pre
  have hidxY_le : idxY_rel ≤ post.length := insertIdx_le_length Y'.card post
  let targetRow : Fin n → ℕ := fun b =>
    if b ∈ X' then idxX
    else if b ∈ Y' then r + 1 + idxY_rel
    else if rowOf lam b < r then
      if rowOf lam b < idxX then rowOf lam b else rowOf lam b + 1
    else
      let j := rowOf lam b - (r + 2)
      if Y'.card = 0 then r + 1 + j
      else r + 1 + (if j < idxY_rel then j else j + 1)
  have htarget_lt : ∀ b : Fin n, targetRow b < μ.parts.length := by
    intro b
    change targetRow b < (head ++ tail).length
    rw [List.length_append, hhead_len]
    dsimp only [targetRow]
    split_ifs with hbX' hbY' hlt1 hlt2 hY0 hlt3
    · omega
    · have hYne : Y'.card ≠ 0 := Finset.card_ne_zero.mpr ⟨b, hbY'⟩
      simp only [tail, hYne, ↓reduceIte, insertDesc_length]; omega
    · omega
    · omega
    · have hrb := rowOf_lt lam b
      have hbr_ne := (hXY'_mem b).not.mp (not_or.mpr ⟨hbX', hbY'⟩)
      have hbr_ge : r + 2 ≤ rowOf lam b := by push Not at hbr_ne; omega
      simp only [tail, hY0, ↓reduceIte, hpost_len]; omega
    · simp only [tail, hY0, ↓reduceIte, insertDesc_length]; omega
    · have hrb := rowOf_lt lam b
      have hbr_ne := (hXY'_mem b).not.mp (not_or.mpr ⟨hbX', hbY'⟩)
      have hbr_ge : r + 2 ≤ rowOf lam b := by push Not at hbr_ne; omega
      simp only [tail, hY0, ↓reduceIte, insertDesc_length, hpost_len]; omega
  have htarget_eq_iff : ∀ b₁ b₂ : Fin n, targetRow b₁ = targetRow b₂ ↔
      (b₁ ∈ X' ∧ b₂ ∈ X') ∨ (b₁ ∈ Y' ∧ b₂ ∈ Y') ∨
      (rowOf lam b₁ ≠ r ∧ rowOf lam b₁ ≠ r + 1 ∧ rowOf lam b₁ = rowOf lam b₂) := by
    intro b₁ b₂
    have hnotXY : ∀ b : Fin n, b ∉ X' → b ∉ Y' →
        rowOf lam b ≠ r ∧ rowOf lam b ≠ r + 1 := by
      intro b h1 h2
      exact not_or.mp ((hXY'_mem b).not.mp (not_or.mpr ⟨h1, h2⟩))
    have hXY_row : ∀ b : Fin n, b ∈ X' ∨ b ∈ Y' →
        rowOf lam b = r ∨ rowOf lam b = r + 1 := fun b => (hXY'_mem b).mp
    constructor
    · intro heq
      by_cases h1X : b₁ ∈ X'
      · by_cases h2X : b₂ ∈ X'
        · exact Or.inl ⟨h1X, h2X⟩
        · exfalso
          dsimp only [targetRow] at heq
          rw [if_pos h1X, if_neg h2X] at heq
          split_ifs at heq <;> omega
      · by_cases h1Y : b₁ ∈ Y'
        · have hYne : Y'.card ≠ 0 := Finset.card_ne_zero.mpr ⟨b₁, h1Y⟩
          by_cases h2Y : b₂ ∈ Y'
          · exact Or.inr (Or.inl ⟨h1Y, h2Y⟩)
          · exfalso
            dsimp only [targetRow] at heq
            rw [if_neg h1X, if_pos h1Y] at heq
            split_ifs at heq <;> omega
        · have h1r := hnotXY b₁ h1X h1Y
          by_cases h2X : b₂ ∈ X'
          · exfalso
            dsimp only [targetRow] at heq
            rw [if_neg h1X, if_neg h1Y, if_pos h2X] at heq
            split_ifs at heq <;> omega
          · by_cases h2Y : b₂ ∈ Y'
            · exfalso
              have hYne : Y'.card ≠ 0 := Finset.card_ne_zero.mpr ⟨b₂, h2Y⟩
              dsimp only [targetRow] at heq
              rw [if_neg h1X, if_neg h1Y, if_neg h2X, if_pos h2Y] at heq
              split_ifs at heq <;> omega
            · have h2r := hnotXY b₂ h2X h2Y
              refine Or.inr (Or.inr ⟨h1r.1, h1r.2, ?_⟩)
              dsimp only [targetRow] at heq
              rw [if_neg h1X, if_neg h1Y, if_neg h2X, if_neg h2Y] at heq
              split_ifs at heq <;> omega
    · intro h
      rcases h with ⟨h1X, h2X⟩ | ⟨h1Y, h2Y⟩ | ⟨h1r, h1r1, hreq⟩
      · simp [targetRow, h1X, h2X]
      · have h1nX : b₁ ∉ X' := Finset.disjoint_right.mp hdisj_XY' h1Y
        have h2nX : b₂ ∉ X' := Finset.disjoint_right.mp hdisj_XY' h2Y
        simp [targetRow, h1nX, h2nX, h1Y, h2Y]
      · have h1nX : b₁ ∉ X' := fun hx => by rcases hXY_row b₁ (Or.inl hx) with h | h <;> omega
        have h1nY : b₁ ∉ Y' := fun hy => by rcases hXY_row b₁ (Or.inr hy) with h | h <;> omega
        have h2nX : b₂ ∉ X' := fun hx => by rcases hXY_row b₂ (Or.inl hx) with h | h <;> omega
        have h2nY : b₂ ∉ Y' := fun hy => by rcases hXY_row b₂ (Or.inr hy) with h | h <;> omega
        simp [targetRow, h1nX, h1nY, h2nX, h2nY, hreq]
  have hfiber_card : ∀ k : Fin μ.parts.length,
      Fintype.card { b : Fin n // targetRow b = k.val } =
      Fintype.card { b : Fin n // rowOf μ b = k.val } := by
    intro ⟨k, hk⟩
    rw [Fintype.card_subtype, Fintype.card_subtype, card_row_eq μ k hk]
    change (Finset.univ.filter (fun b : Fin n => targetRow b = k)).card = (head ++ tail)[k]'hk
    by_cases hk_head : k < r + 1
    · have hget_head : (head ++ tail)[k]'hk = head[k]'(by rw [hhead_len]; omega) :=
        List.getElem_append_left (by rw [hhead_len]; omega)
      rw [hget_head]
      by_cases hkX : k = idxX
      · subst hkX
        rw [insertDesc_getElem_eq]
        have hset : Finset.univ.filter (fun b : Fin n => targetRow b = idxX) = X' := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro heq
            by_contra hbX'
            dsimp only [targetRow] at heq
            rw [if_neg hbX'] at heq
            split_ifs at heq <;> omega
          · intro hbX'; simp [targetRow, hbX']
        rw [hset]
      · by_cases hklt : k < idxX
        · rw [insertDesc_getElem_lt X'.card pre hklt]
          have hpre_get : pre[k]'(by rw [hpre_len]; omega) = lam.parts[k]'(by omega) := List.getElem_take
          rw [hpre_get, ← card_row_eq lam k (by omega)]
          congr 1; ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro heq
            have hbX' : b ∉ X' := fun h => by simp [targetRow, h] at heq; omega
            have hbY' : b ∉ Y' := fun h => by
              have : targetRow b = r + 1 + idxY_rel := by simp [targetRow, hbX', h]
              omega
            dsimp only [targetRow] at heq
            rw [if_neg hbX', if_neg hbY'] at heq
            split_ifs at heq <;> omega
          · intro hrb
            have hbX' : b ∉ X' := fun h => by rcases (hXY'_mem b).mp (Or.inl h) with h1 | h1 <;> omega
            have hbY' : b ∉ Y' := fun h => by rcases (hXY'_mem b).mp (Or.inr h) with h1 | h1 <;> omega
            simp [targetRow, hbX', hbY', hrb, hklt, show k < r by omega]
        · have hkm1 : insertIdx X'.card pre ≤ k - 1 := by omega
          have hkm1_lt : k - 1 < pre.length := by rw [hpre_len]; omega
          have hget : head[k]'(by rw [hhead_len]; omega) = pre[k - 1]'hkm1_lt := by
            have h1 := insertDesc_getElem_ge X'.card pre hkm1 hkm1_lt
            convert h1 using 2; omega
          rw [hget]
          have hpre_get : pre[k - 1]'hkm1_lt = lam.parts[k - 1]'(by omega) := List.getElem_take
          rw [hpre_get, ← card_row_eq lam (k - 1) (by omega)]
          congr 1; ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro heq
            have hbX' : b ∉ X' := fun h => by simp [targetRow, h] at heq; omega
            have hbY' : b ∉ Y' := fun h => by
              have : targetRow b = r + 1 + idxY_rel := by simp [targetRow, hbX', h]
              omega
            dsimp only [targetRow] at heq
            rw [if_neg hbX', if_neg hbY'] at heq
            split_ifs at heq <;> omega
          · intro hrb
            have hbX' : b ∉ X' := fun h => by rcases (hXY'_mem b).mp (Or.inl h) with h1 | h1 <;> omega
            have hbY' : b ∉ Y' := fun h => by rcases (hXY'_mem b).mp (Or.inr h) with h1 | h1 <;> omega
            have hnotlt : ¬ k - 1 < idxX := by omega
            simp [targetRow, hbX', hbY', hrb, hnotlt, show k - 1 < r by omega]; omega
    · have hk_tail : head.length ≤ k := by rw [hhead_len]; omega
      have hget_tail : (head ++ tail)[k]'hk = tail[k - (r + 1)]'(by
          rw [List.length_append, hhead_len] at hk; omega) := by
        rw [List.getElem_append_right hk_tail]; simp [hhead_len]
      rw [hget_tail]
      set j := k - (r + 1)
      by_cases hY0 : Y'.card = 0
      · have hYempty : Y' = ∅ := Finset.card_eq_zero.mp hY0
        simp only [tail, hY0, ↓reduceIte]
        have hj_lt : j < post.length := by
          rw [List.length_append, hhead_len] at hk
          simp only [tail, hY0, ↓reduceIte] at hk; omega
        have hpost_get : post[j]'hj_lt = lam.parts[r + 2 + j]'(by rw [hpost_len] at hj_lt; omega) :=
          List.getElem_drop
        rw [hpost_get, ← card_row_eq lam (r + 2 + j) (by rw [hpost_len] at hj_lt; omega)]
        congr 1; ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro heq
          have hbX' : b ∉ X' := fun h => by simp [targetRow, h] at heq; omega
          have hbY' : b ∉ Y' := by simp [hYempty]
          have hbr := not_or.mp ((hXY'_mem b).not.mp (not_or.mpr ⟨hbX', hbY'⟩))
          dsimp only [targetRow] at heq
          rw [if_neg hbX', if_neg hbY'] at heq
          split_ifs at heq <;> omega
        · intro hrb
          have hbX' : b ∉ X' := fun h => by rcases (hXY'_mem b).mp (Or.inl h) with h1 | h1 <;> omega
          have hbY' : b ∉ Y' := by simp [hYempty]
          have hnotr : ¬ r + 2 + j < r := by omega
          simp [targetRow, hbX', hbY', hrb, hnotr, hY0]; omega
      · simp only [tail, hY0, ↓reduceIte]
        by_cases hjY : j = idxY_rel
        · have hgetY : (insertDesc Y'.card post)[j]'(by rw [insertDesc_length]; rw [hjY]; exact Nat.lt_succ_of_le hidxY_le) = Y'.card := by
            have h1 := insertDesc_getElem_eq Y'.card post
            convert h1 using 2
          rw [hgetY]
          have hset : Finset.univ.filter (fun b : Fin n => targetRow b = k) = Y' := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro heq
              by_contra hbY'
              have hbX' : b ∉ X' := fun h => by simp [targetRow, h] at heq; omega
              dsimp only [targetRow] at heq
              rw [if_neg hbX', if_neg hbY'] at heq
              split_ifs at heq <;> omega
            · intro hbY'
              have hbX' : b ∉ X' := Finset.disjoint_right.mp hdisj_XY' hbY'
              simp [targetRow, hbX', hbY']; omega
          rw [hset]
        · by_cases hjlt : j < idxY_rel
          · rw [insertDesc_getElem_lt Y'.card post hjlt]
            have hpost_get : post[j]'(by omega) = lam.parts[r + 2 + j]'(by rw [hpost_len] at hidxY_le; omega) :=
              List.getElem_drop
            rw [hpost_get, ← card_row_eq lam (r + 2 + j) (by rw [hpost_len] at hidxY_le; omega)]
            congr 1; ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro heq
              have hbX' : b ∉ X' := fun h => by simp [targetRow, h] at heq; omega
              have hbY' : b ∉ Y' := fun h => by
                have : targetRow b = r + 1 + idxY_rel := by simp [targetRow, hbX', h]
                omega
              have hbr := not_or.mp ((hXY'_mem b).not.mp (not_or.mpr ⟨hbX', hbY'⟩))
              dsimp only [targetRow] at heq
              rw [if_neg hbX', if_neg hbY'] at heq
              split_ifs at heq <;> omega
            · intro hrb
              have hbX' : b ∉ X' := fun h => by rcases (hXY'_mem b).mp (Or.inl h) with h1 | h1 <;> omega
              have hbY' : b ∉ Y' := fun h => by rcases (hXY'_mem b).mp (Or.inr h) with h1 | h1 <;> omega
              have hnotr : ¬ r + 2 + j < r := by omega
              simp [targetRow, hbX', hbY', hrb, hnotr, hY0, hjlt]; omega
          · have hjm1_ge : idxY_rel ≤ j - 1 := by omega
            have hjm1_lt : j - 1 < post.length := by
              rw [List.length_append, hhead_len] at hk
              simp only [tail, hY0, ↓reduceIte, insertDesc_length] at hk; omega
            have hget : (insertDesc Y'.card post)[j]'(by rw [insertDesc_length]; omega) =
                post[j - 1]'hjm1_lt := by
              have h1 := insertDesc_getElem_ge Y'.card post hjm1_ge hjm1_lt
              convert h1 using 2; omega
            rw [hget]
            have hpost_get : post[j - 1]'hjm1_lt =
                lam.parts[r + 2 + (j - 1)]'(by rw [hpost_len] at hjm1_lt; omega) := List.getElem_drop
            rw [hpost_get, ← card_row_eq lam (r + 2 + (j - 1)) (by rw [hpost_len] at hjm1_lt; omega)]
            congr 1; ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro heq
              have hbX' : b ∉ X' := fun h => by simp [targetRow, h] at heq; omega
              have hbY' : b ∉ Y' := fun h => by
                have : targetRow b = r + 1 + idxY_rel := by simp [targetRow, hbX', h]
                omega
              have hbr := not_or.mp ((hXY'_mem b).not.mp (not_or.mpr ⟨hbX', hbY'⟩))
              dsimp only [targetRow] at heq
              rw [if_neg hbX', if_neg hbY'] at heq
              split_ifs at heq <;> omega
            · intro hrb
              have hbX' : b ∉ X' := fun h => by rcases (hXY'_mem b).mp (Or.inl h) with h1 | h1 <;> omega
              have hbY' : b ∉ Y' := fun h => by rcases (hXY'_mem b).mp (Or.inr h) with h1 | h1 <;> omega
              have hnotr : ¬ r + 2 + (j - 1) < r := by omega
              have hnotj : ¬ j - 1 < idxY_rel := by omega
              simp [targetRow, hbX', hbY', hrb, hnotr, hY0, hnotj]; omega
  let eFib : ∀ k : Fin μ.parts.length,
      { b : Fin n // targetRow b = k.val } ≃ { b : Fin n // rowOf μ b = k.val } :=
    fun k => Fintype.equivOfCardEq (hfiber_card k)
  let eDom : Fin n ≃ Σ k : Fin μ.parts.length, { b : Fin n // targetRow b = k.val } :=
    (Equiv.sigmaFiberEquiv (fun b : Fin n => (⟨targetRow b, htarget_lt b⟩ : Fin μ.parts.length))).symm.trans
      (Equiv.sigmaCongrRight fun k => Equiv.subtypeEquivRight (fun b => Fin.ext_iff))
  let eCod : (Σ k : Fin μ.parts.length, { b : Fin n // rowOf μ b = k.val }) ≃ Fin n :=
    (Equiv.sigmaCongrRight fun k => Equiv.subtypeEquivRight (fun b => Fin.ext_iff.symm)).trans
      (Equiv.sigmaFiberEquiv (fun b : Fin n => (⟨rowOf μ b, rowOf_lt μ b⟩ : Fin μ.parts.length)))
  let w : Equiv.Perm (Fin n) := eDom.trans ((Equiv.sigmaCongrRight eFib).trans eCod)
  have hw_row : ∀ b : Fin n, rowOf μ (w b) = targetRow b := by
    intro b
    change rowOf μ (eCod ⟨⟨targetRow b, htarget_lt b⟩, eFib ⟨targetRow b, htarget_lt b⟩ ⟨b, rfl⟩⟩) = _
    exact (eFib ⟨targetRow b, htarget_lt b⟩ ⟨b, rfl⟩).2
  apply sum_right_invariant_mem_dominanceIdeal hμ_dom hμ_ne w t'
  intro σ hσ u hu
  have hu_row : ∀ b : Fin n, targetRow ((w⁻¹ * u * w) b) = targetRow b := by
    intro b
    rw [← hw_row, ← hw_row]
    have h1 : w ((w⁻¹ * u * w) b) = u (w b) := by simp [Equiv.Perm.mul_def]
    rw [h1]
    exact (mem_rowStab μ u).mp hu (w b)
  have hσ' := (Finset.mem_filter.mp hσ).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro b hbr
    have heq := (htarget_eq_iff _ b).mp (hu_row b)
    have hnotX : b ∉ X' := fun h => by rcases (hXY'_mem b).mp (Or.inl h) with h1 | h1 <;> omega
    have hnotY : b ∉ Y' := fun h => by rcases (hXY'_mem b).mp (Or.inr h) with h1 | h1 <;> omega
    rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1r, h1r1, hreq⟩
    · exact absurd h2 hnotX
    · exact absurd h2 hnotY
    · change rowOf lam (σ ((w⁻¹ * u * w) b)) = rowOf lam b
      rw [hσ'.1 _ ⟨h1r, h1r1⟩, hreq]
  · intro b hbY'
    have heq := (htarget_eq_iff _ b).mp (hu_row b)
    have hnotX : b ∉ X' := Finset.disjoint_right.mp hdisj_XY' hbY'
    have hb_in : rowOf lam b = r ∨ rowOf lam b = r + 1 := (hXY'_mem b).mp (Or.inr hbY')
    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1r, h1r1, hreq⟩
    · exact absurd h2 hnotX
    · exact hσ'.2 _ h1
    · exfalso; rcases hb_in with h | h <;> omega

private lemma coeff_finset_sum {R : Type*} [CommRing R] {G ι : Type*}
    (s : Finset ι) (f : ι → MonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).coeff g + (∑ x ∈ t, f x).coeff g = _
    rw [ih]

private lemma mathasSpecht_span_std {R : Type*} [CommRing R] {n : ℕ} (lam : Partition n) :
    Submodule.span R (Set.range (fun t : StdTableau lam => mathasElem R lam t.1)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  induction x using Submodule.Quotient.induction_on with
  | H b =>
    rcases b with ⟨bval, hbM⟩
    change (Submodule.Quotient.mk ⟨bval, hbM⟩ : mathasSpecht R lam) ∈ _
    induction hbM using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨t, rfl⟩
      change mathasElem R lam t ∈ _
      have hrow_eq : ∀ u : Equiv.Perm (Fin n), ∀ σ ∈ rowStab lam,
          mathasElem R lam (σ * u) = mathasElem R lam u := by
        intro u σ hσ
        unfold mathasElem
        congr 1
        apply Subtype.ext
        exact tabloidElem_eq_of_rowStab lam hσ u
      have haux : ∀ W : ℕ, ∀ t : Equiv.Perm (Fin n), rowWeight lam t = W →
          mathasElem R lam t ∈
            Submodule.span R (Set.range (fun s : StdTableau lam => mathasElem R lam s.1)) := by
        intro W
        induction W using Nat.strongRecOn with
        | ind W ih =>
          intro t hW
          rcases existsUnique_rowStandard lam t with ⟨t', ⟨hrow_std, hσ₀⟩, _⟩
          have ht'_mul : (t' * t⁻¹) * t = t' := by simp [mul_assoc]
          have ht'_eq : mathasElem R lam t = mathasElem R lam t' := by
            rw [← ht'_mul, hrow_eq t (t' * t⁻¹) hσ₀]
          have hW' : rowWeight lam t' = W := by
            rw [← ht'_mul, rowWeight_rowStab lam hσ₀, hW]
          rw [ht'_eq]
          by_cases hcol_std : IsColStandard lam t'
          · exact Submodule.subset_span ⟨⟨t', hrow_std, hcol_std⟩, rfl⟩
          · rcases exists_adj_col_descent lam hcol_std with
              ⟨r, c, hr1, hc1, b₁, b₂, hb₁r, hb₁c, hb₂r, hb₂c, hdesc⟩
            have hr0 : r < lam.parts.length := by omega
            have hc0 : c < lam.parts[r]'hr0 :=
              lt_of_lt_of_le hc1 (partition_parts_anti lam hr0 hr1 (by omega))
            let L : Finset (Fin n) := Finset.univ.filter (fun b => rowOf lam b = r ∧ colOf lam b < c)
            let A : Finset (Fin n) := Finset.univ.filter (fun b => rowOf lam b = r ∧ c ≤ colOf lam b)
            let B : Finset (Fin n) := Finset.univ.filter (fun b => rowOf lam b = r + 1 ∧ colOf lam b ≤ c)
            let U : Finset (Fin n) := Finset.univ.filter (fun b => rowOf lam b = r + 1 ∧ c < colOf lam b)
            let X : Finset (Fin n) := A ∪ B
            have hdisj_AB : Disjoint A B := by
              rw [Finset.disjoint_left]
              intro b hbA hbB
              have h1 := (Finset.mem_filter.mp hbA).2.1
              have h2 := (Finset.mem_filter.mp hbB).2.1
              omega
            have hAX : A ⊆ X := Finset.subset_union_left
            have hcard_L : L.card = c := by
              rw [← Finset.card_range c]
              refine Finset.card_nbij (fun b => colOf lam b) ?_ ?_ ?_
              · intro b hb
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hb).2.2)
              · intro x hx y hy hxy
                exact (box_eq_iff lam x y).mpr ⟨(Finset.mem_filter.mp hx).2.1.trans
                  (Finset.mem_filter.mp hy).2.1.symm, hxy⟩
              · intro j hj
                have hjlt : j < c := Finset.mem_range.mp (Finset.mem_coe.mp hj)
                rcases box_exists lam hr0 (lt_trans hjlt hc0) with ⟨b, hbr, hbc⟩
                exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, hbc ▸ hjlt⟩), hbc⟩
            have hcard_A : A.card = lam.parts[r]'hr0 - c := by
              rw [← Finset.card_range (lam.parts[r]'hr0 - c)]
              refine Finset.card_nbij (fun b => colOf lam b - c) ?_ ?_ ?_
              · intro b hb
                have hbr := (Finset.mem_filter.mp hb).2.1
                have hbc := colOf_lt lam b
                simp only [hbr] at hbc
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
              · intro x hx y hy hxy
                have hxr := (Finset.mem_filter.mp hx).2.1
                have hxc := (Finset.mem_filter.mp hx).2.2
                have hyr := (Finset.mem_filter.mp hy).2.1
                have hyc := (Finset.mem_filter.mp hy).2.2
                dsimp only at hxy
                exact (box_eq_iff lam x y).mpr ⟨hxr.trans hyr.symm, by omega⟩
              · intro j hj
                have hjlt : j < lam.parts[r]'hr0 - c := Finset.mem_range.mp (Finset.mem_coe.mp hj)
                rcases box_exists lam hr0 (by omega : j + c < lam.parts[r]'hr0) with ⟨b, hbr, hbc⟩
                refine ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, by omega⟩), by dsimp only; omega⟩
            have hcard_B : B.card = c + 1 := by
              rw [← Finset.card_range (c + 1)]
              refine Finset.card_nbij (fun b => colOf lam b) ?_ ?_ ?_
              · intro b hb
                have hbc := (Finset.mem_filter.mp hb).2.2
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
              · intro x hx y hy hxy
                exact (box_eq_iff lam x y).mpr ⟨(Finset.mem_filter.mp hx).2.1.trans
                  (Finset.mem_filter.mp hy).2.1.symm, hxy⟩
              · intro j hj
                have hjlt : j < c + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
                rcases box_exists lam hr1 (by omega : j < lam.parts[r + 1]'hr1) with ⟨b, hbr, hbc⟩
                exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, by omega⟩), hbc⟩
            have hcard_U : U.card = lam.parts[r + 1]'hr1 - (c + 1) := by
              rw [← Finset.card_range (lam.parts[r + 1]'hr1 - (c + 1))]
              refine Finset.card_nbij (fun b => colOf lam b - (c + 1)) ?_ ?_ ?_
              · intro b hb
                have hbr := (Finset.mem_filter.mp hb).2.1
                have hbc_gt := (Finset.mem_filter.mp hb).2.2
                have hbc := colOf_lt lam b
                simp only [hbr] at hbc
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
              · intro x hx y hy hxy
                have hxr := (Finset.mem_filter.mp hx).2.1
                have hxc := (Finset.mem_filter.mp hx).2.2
                have hyr := (Finset.mem_filter.mp hy).2.1
                have hyc := (Finset.mem_filter.mp hy).2.2
                dsimp only at hxy
                exact (box_eq_iff lam x y).mpr ⟨hxr.trans hyr.symm, by omega⟩
              · intro j hj
                have hjlt : j < lam.parts[r + 1]'hr1 - (c + 1) := Finset.mem_range.mp (Finset.mem_coe.mp hj)
                rcases box_exists lam hr1 (by omega : j + (c + 1) < lam.parts[r + 1]'hr1) with ⟨b, hbr, hbc⟩
                refine ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, by omega⟩), by dsimp only; omega⟩
            have hcard_X : X.card = lam.parts[r]'hr0 + 1 := by
              rw [Finset.card_union_of_disjoint hdisj_AB, hcard_A, hcard_B]; omega
            -- For each L' ⊆ L, build the dominance-ideal element E(L')
            let Sperm : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun L' =>
              Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
                (∀ b : Fin n, rowOf lam b ≠ r ∧ rowOf lam b ≠ r + 1 → rowOf lam (σ b) = rowOf lam b) ∧
                (∀ b ∈ L' ∪ U, rowOf lam (σ b) = r + 1))
            have hE_mem : ∀ L' ∈ L.powerset,
                (∑ σ ∈ Sperm L', MonoidAlgebra.single (σ * t') (1 : R)) ∈ dominanceIdeal R lam :=
              fun L' hL' => row_garnir_dom_mem lam t' r c hr1 hc1 L' (Finset.mem_powerset.mp hL')
            -- Inclusion-exclusion identity
            rcases exists_subset_coset_reps X A hAX with ⟨ρ, hρA, hρ⟩
            have hie : (∑ L' ∈ L.powerset, ((-1 : R) ^ L'.card) •
                  (∑ σ ∈ Sperm L', MonoidAlgebra.single (σ * t') (1 : R))) =
                ∑ S ∈ X.powersetCard A.card, tabloidElem R lam (ρ S * t') := by
              apply MonoidAlgebra.ext
              apply Finsupp.ext
              intro g
              set σ := g * t'⁻¹
              have hg_eq : g = σ * t' := by simp [σ]
              -- LHS coefficient at g
              have hlhs : (∑ L' ∈ L.powerset, ((-1 : R) ^ L'.card) •
                  (∑ τ ∈ Sperm L', MonoidAlgebra.single (τ * t') (1 : R))).coeff g =
                  ∑ L' ∈ L.powerset, if σ ∈ Sperm L' then (-1 : R) ^ L'.card else 0 := by
                rw [coeff_finset_sum]
                refine Finset.sum_congr rfl fun L' _ => ?_
                change ((-1 : R) ^ L'.card) * (∑ τ ∈ Sperm L', MonoidAlgebra.single (τ * t') (1 : R)).coeff g = _
                rw [coeff_finset_sum]
                have hinner : (∑ τ ∈ Sperm L', (MonoidAlgebra.single (τ * t') (1 : R)).coeff g) =
                    if σ ∈ Sperm L' then (1 : R) else 0 := by
                  have h1 : ∀ τ : Equiv.Perm (Fin n),
                      (MonoidAlgebra.single (τ * t') (1 : R)).coeff g = if τ = σ then 1 else 0 := by
                    intro τ
                    rw [MonoidAlgebra.coeff_single]
                    by_cases h : τ = σ
                    · subst h; simp [hg_eq]
                    · have hne : τ * t' ≠ g := fun heq => h (by rw [hg_eq] at heq; exact mul_right_cancel heq)
                      simp [hne, h]
                  simp_rw [h1]
                  rw [Finset.sum_ite_eq']
                rw [hinner]
                split_ifs <;> simp
              -- RHS coefficient at g
              have hrhs : (∑ S ∈ X.powersetCard A.card, tabloidElem R lam (ρ S * t')).coeff g =
                  ∑ S ∈ X.powersetCard A.card, if σ * (ρ S)⁻¹ ∈ rowStab lam then (1 : R) else 0 := by
                rw [coeff_finset_sum]
                refine Finset.sum_congr rfl fun S _ => ?_
                change (tabloidElem R lam (ρ S * t')).coeff g = _
                rw [coeff_tabloidElem]
                have hmul : g * (ρ S * t')⁻¹ = σ * (ρ S)⁻¹ := by
                  simp [σ, mul_assoc]
                rw [hmul]
              rw [hlhs, hrhs]
              -- Check both sides: 1 iff σ preserves non-{r,r+1} rows, maps L to r, maps U to r+1
              by_cases hgood : (∀ b : Fin n, rowOf lam b ≠ r ∧ rowOf lam b ≠ r + 1 →
                    rowOf lam (σ b) = rowOf lam b) ∧
                  (∀ b ∈ U, rowOf lam (σ b) = r + 1)
              · let D : Finset (Fin n) := L.filter (fun b => rowOf lam (σ b) = r + 1)
                have hmem_Sperm : ∀ L' ∈ L.powerset, σ ∈ Sperm L' ↔ L' ∈ D.powerset := by
                  intro L' hL'
                  have hL'sub : L' ⊆ L := Finset.mem_powerset.mp hL'
                  simp only [Sperm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
                  constructor
                  · intro h b hb
                    exact Finset.mem_filter.mpr ⟨hL'sub hb, h.2 b (Finset.mem_union_left _ hb)⟩
                  · intro h
                    refine ⟨hgood.1, fun b hb => ?_⟩
                    rcases Finset.mem_union.mp hb with hbL' | hbU
                    · exact (Finset.mem_filter.mp (h hbL')).2
                    · exact hgood.2 b hbU
                have hlhs2 : (∑ L' ∈ L.powerset, if σ ∈ Sperm L' then (-1 : R) ^ L'.card else 0) =
                    if D = ∅ then 1 else 0 := by
                  rw [← sum_powerset_neg_one_pow D]
                  have hDsub : D.powerset ⊆ L.powerset := Finset.powerset_mono.mpr (Finset.filter_subset _ L)
                  rw [← Finset.sum_filter]
                  refine Finset.sum_congr ?_ (fun _ _ => rfl)
                  ext L'
                  simp only [Finset.mem_filter]
                  constructor
                  · intro ⟨h1, h2⟩; exact (hmem_Sperm L' h1).mp h2
                  · intro h1; exact ⟨hDsub h1, (hmem_Sperm L' (hDsub h1)).mpr h1⟩
                rw [hlhs2]
                have hσ_rr1' : ∀ b : Fin n, rowOf lam b = r ∨ rowOf lam b = r + 1 →
                    rowOf lam (σ b) = r ∨ rowOf lam (σ b) = r + 1 := by
                  let Out : Finset (Fin n) := Finset.univ.filter (fun x => rowOf lam x ≠ r ∧ rowOf lam x ≠ r + 1)
                  have himg : Out.image σ ⊆ Out := by
                    intro y hy
                    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
                    have hxr := (Finset.mem_filter.mp hx).2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hgood.1 x hxr]; exact hxr⟩
                  have heq_out : Out.image σ = Out :=
                    Finset.eq_of_subset_of_card_le himg (by rw [Finset.card_image_of_injective _ σ.injective])
                  intro b hb
                  by_contra hnot
                  push Not at hnot
                  have hmem : σ b ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
                  rw [← heq_out] at hmem
                  rcases Finset.mem_image.mp hmem with ⟨x, hx, hx_eq⟩
                  have : x = b := σ.injective hx_eq
                  subst this
                  have hxr := (Finset.mem_filter.mp hx).2
                  rcases hb with h | h <;> omega
                by_cases hD : D = ∅
                · rw [if_pos hD]
                  have hL_to_r : ∀ b ∈ L, rowOf lam (σ b) = r := by
                    intro b hbL
                    have hnot1 : rowOf lam (σ b) ≠ r + 1 := by
                      intro h1
                      have : b ∈ D := Finset.mem_filter.mpr ⟨hbL, h1⟩
                      rw [hD] at this; exact Finset.notMem_empty _ this
                    rcases hσ_rr1' b (Or.inl (Finset.mem_filter.mp hbL).2.1) with h | h
                    · exact h
                    · exact absurd h hnot1
                  let S₀ : Finset (Fin n) := X.filter (fun b => rowOf lam (σ b) = r)
                  have hS₀_card : S₀.card = A.card := by
                    let RowR : Finset (Fin n) := Finset.univ.filter (fun b => rowOf lam b = r)
                    have hpre_eq : RowR.image (fun x => σ⁻¹ x) = L ∪ S₀ := by
                      ext b
                      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_union, RowR, S₀]
                      constructor
                      · rintro ⟨y, hyr, rfl⟩
                        have hσb : rowOf lam (σ (σ⁻¹ y)) = r := by simpa using hyr
                        have hrr1 : rowOf lam (σ⁻¹ y) = r ∨ rowOf lam (σ⁻¹ y) = r + 1 := by
                          by_contra hnot
                          push Not at hnot
                          have := hgood.1 (σ⁻¹ y) hnot
                          rw [hσb] at this; exact hnot.1 this.symm
                        rcases hrr1 with h1 | h1
                        · by_cases hbc : colOf lam (σ⁻¹ y) < c
                          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hbc⟩)
                          · exact Or.inr ⟨Finset.mem_union_left _
                              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by omega⟩), hσb⟩
                        · by_cases hbc : colOf lam (σ⁻¹ y) ≤ c
                          · exact Or.inr ⟨Finset.mem_union_right _
                              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hbc⟩), hσb⟩
                          · exfalso
                            have hbU : σ⁻¹ y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by omega⟩
                            have := hgood.2 _ hbU
                            omega
                      · intro h
                        rcases h with hbL | ⟨_, hσb⟩
                        · exact ⟨σ b, hL_to_r b hbL, by simp⟩
                        · exact ⟨σ b, hσb, by simp⟩
                    have hdisj_LS₀ : Disjoint L S₀ := by
                      rw [Finset.disjoint_left]
                      intro b hbL hbS₀
                      have h1 := (Finset.mem_filter.mp hbL).2
                      rcases Finset.mem_union.mp (Finset.mem_filter.mp hbS₀).1 with hA | hB
                      · have h2 := (Finset.mem_filter.mp hA).2; omega
                      · have h2 := (Finset.mem_filter.mp hB).2; omega
                    have hRowR_card : RowR.card = lam.parts[r]'hr0 := by
                      rw [← Finset.card_range (lam.parts[r]'hr0)]
                      refine Finset.card_nbij (fun b => colOf lam b) ?_ ?_ ?_
                      · intro b hb
                        have hbr := (Finset.mem_filter.mp hb).2
                        have hbc := colOf_lt lam b
                        simp only [hbr] at hbc
                        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hbc)
                      · intro x hx y hy hxy
                        exact (box_eq_iff lam x y).mpr ⟨(Finset.mem_filter.mp hx).2.trans
                          (Finset.mem_filter.mp hy).2.symm, hxy⟩
                      · intro j hj
                        rcases box_exists lam hr0 (Finset.mem_range.mp (Finset.mem_coe.mp hj)) with ⟨b, hbr, hbc⟩
                        exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr⟩), hbc⟩
                    have hcard_eq : RowR.card = L.card + S₀.card := by
                      rw [← Finset.card_image_of_injective RowR (fun _ _ h => σ⁻¹.injective h), hpre_eq,
                        Finset.card_union_of_disjoint hdisj_LS₀]
                    omega
                  have hS₀_mem : S₀ ∈ X.powersetCard A.card :=
                    Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ X, hS₀_card⟩
                  have hS₀_stab : σ * (ρ S₀)⁻¹ ∈ rowStab lam := by
                    rw [mem_rowStab]
                    intro b
                    have hρS₀ := hρ S₀ hS₀_mem
                    change rowOf lam (σ ((ρ S₀)⁻¹ b)) = rowOf lam b
                    by_cases hbX : b ∈ X
                    · have hpreX : (ρ S₀)⁻¹ b ∈ X := by
                        by_contra hnot
                        have h1 := hρS₀.1 ((ρ S₀)⁻¹ b) hnot
                        have h2 : b = (ρ S₀)⁻¹ b := by simpa using h1
                        exact hnot (h2 ▸ hbX)
                      rcases Finset.mem_union.mp hbX with hbA | hbB
                      · have hpreS₀ : (ρ S₀)⁻¹ b ∈ S₀ := (hρS₀.2 _).mpr (by simpa using hbA)
                        rw [(Finset.mem_filter.mp hpreS₀).2, (Finset.mem_filter.mp hbA).2.1]
                      · have hnotA : b ∉ A := Finset.disjoint_right.mp hdisj_AB hbB
                        have hnotS₀ : (ρ S₀)⁻¹ b ∉ S₀ := fun h => hnotA (by simpa using (hρS₀.2 _).mp h)
                        have hnotr : rowOf lam (σ ((ρ S₀)⁻¹ b)) ≠ r :=
                          fun h => hnotS₀ (Finset.mem_filter.mpr ⟨hpreX, h⟩)
                        have hrr1 : rowOf lam ((ρ S₀)⁻¹ b) = r ∨ rowOf lam ((ρ S₀)⁻¹ b) = r + 1 := by
                          rcases Finset.mem_union.mp hpreX with h | h
                          · exact Or.inl (Finset.mem_filter.mp h).2.1
                          · exact Or.inr (Finset.mem_filter.mp h).2.1
                        rcases hσ_rr1' _ hrr1 with h | h
                        · exact absurd h hnotr
                        · rw [h, (Finset.mem_filter.mp hbB).2.1]
                    · have hfix : (ρ S₀)⁻¹ b = b := by
                        have h1 := hρS₀.1 b hbX
                        exact (Equiv.Perm.inv_eq_iff_eq.mpr h1.symm)
                      rw [hfix]
                      by_cases hbr : rowOf lam b = r
                      · have hbL : b ∈ L := by
                          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, ?_⟩
                          by_contra hge
                          exact hbX (Finset.mem_union_left _
                            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, by omega⟩))
                        rw [hL_to_r b hbL, hbr]
                      · by_cases hbr1 : rowOf lam b = r + 1
                        · have hbU : b ∈ U := by
                            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr1, ?_⟩
                            by_contra hle
                            exact hbX (Finset.mem_union_right _
                              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr1, by omega⟩))
                          rw [hgood.2 b hbU, hbr1]
                        · exact hgood.1 b ⟨hbr, hbr1⟩
                  rw [Finset.sum_eq_single S₀]
                  · simp [hS₀_stab]
                  · intro S hS hSne
                    rw [if_neg]
                    intro hstab
                    apply hSne
                    have hρS := hρ S hS
                    ext b
                    constructor
                    · intro hbS
                      have hbX : b ∈ X := (Finset.mem_powersetCard.mp hS).1 hbS
                      have hρbA : ρ S b ∈ A := (hρS.2 b).mp hbS
                      have hrow := (mem_rowStab lam _).mp hstab (ρ S b)
                      have hrow' : rowOf lam (σ b) = r := by
                        simpa [Equiv.Perm.mul_def, (Finset.mem_filter.mp hρbA).2.1] using hrow
                      exact Finset.mem_filter.mpr ⟨hbX, hrow'⟩
                    · intro hbS₀
                      have hbX : b ∈ X := (Finset.mem_filter.mp hbS₀).1
                      have hrowσ : rowOf lam (σ b) = r := (Finset.mem_filter.mp hbS₀).2
                      have hrow := (mem_rowStab lam _).mp hstab (ρ S b)
                      have hrowρ : rowOf lam (ρ S b) = r := by
                        have : rowOf lam (σ b) = rowOf lam (ρ S b) := by
                          simpa [Equiv.Perm.mul_def] using hrow
                        omega
                      by_contra hnotS
                      have hnotA : ρ S b ∉ A := fun h => hnotS ((hρS.2 b).mpr h)
                      have hρX : ρ S b ∈ X := by
                        by_contra hnotX
                        have h1 := hρS.1 (ρ S b) hnotX
                        rw [(ρ S).injective h1] at hnotX; exact hnotX hbX
                      rcases Finset.mem_union.mp hρX with hA | hB
                      · exact hnotA hA
                      · have := (Finset.mem_filter.mp hB).2.1; omega
                  · intro hnot; exact absurd hS₀_mem hnot
                · -- D ≠ ∅: RHS is also 0
                  rw [if_neg hD]
                  symm
                  apply Finset.sum_eq_zero
                  intro S hS
                  rw [if_neg]
                  intro hstab
                  obtain ⟨b, hbD⟩ := Finset.nonempty_iff_ne_empty.mpr hD
                  have hbL : b ∈ L := (Finset.mem_filter.mp hbD).1
                  have hσb : rowOf lam (σ b) = r + 1 := (Finset.mem_filter.mp hbD).2
                  have hb_notX : b ∉ X := by
                    intro hX
                    have h1 := (Finset.mem_filter.mp hbL).2
                    rcases Finset.mem_union.mp hX with hA | hB
                    · have h2 := (Finset.mem_filter.mp hA).2; omega
                    · have h2 := (Finset.mem_filter.mp hB).2; omega
                  have hfix : (ρ S)⁻¹ b = b :=
                    Equiv.Perm.inv_eq_iff_eq.mpr ((hρ S hS).1 b hb_notX).symm
                  have hrow := (mem_rowStab lam _).mp hstab b
                  have hrow' : rowOf lam (σ b) = rowOf lam b := by
                    simpa [Equiv.Perm.mul_def, hfix] using hrow
                  have hbr : rowOf lam b = r := (Finset.mem_filter.mp hbL).2.1
                  omega
              · -- ¬ hgood: both sides are 0
                have hlhs0 : (∑ L' ∈ L.powerset, if σ ∈ Sperm L' then (-1 : R) ^ L'.card else 0) = 0 := by
                  apply Finset.sum_eq_zero
                  intro L' _
                  rw [if_neg]
                  intro hmem
                  have h := (Finset.mem_filter.mp hmem).2
                  exact hgood ⟨h.1, fun b hb => h.2 b (Finset.mem_union_right _ hb)⟩
                have hrhs0 : (∑ S ∈ X.powersetCard A.card,
                    if σ * (ρ S)⁻¹ ∈ rowStab lam then (1 : R) else 0) = 0 := by
                  apply Finset.sum_eq_zero
                  intro S hS
                  rw [if_neg]
                  intro hstab
                  apply hgood
                  refine ⟨?_, ?_⟩
                  · intro b hbr
                    have hb_notX : b ∉ X := by
                      intro hX
                      rcases Finset.mem_union.mp hX with hA | hB
                      · exact hbr.1 (Finset.mem_filter.mp hA).2.1
                      · exact hbr.2 (Finset.mem_filter.mp hB).2.1
                    have hfix : (ρ S)⁻¹ b = b :=
                      Equiv.Perm.inv_eq_iff_eq.mpr ((hρ S hS).1 b hb_notX).symm
                    have hrow := (mem_rowStab lam _).mp hstab b
                    simpa [Equiv.Perm.mul_def, hfix] using hrow
                  · intro b hbU
                    have hb_notX : b ∉ X := by
                      intro hX
                      have h1 := (Finset.mem_filter.mp hbU).2
                      rcases Finset.mem_union.mp hX with hA | hB
                      · have h2 := (Finset.mem_filter.mp hA).2; omega
                      · have h2 := (Finset.mem_filter.mp hB).2; omega
                    have hfix : (ρ S)⁻¹ b = b :=
                      Equiv.Perm.inv_eq_iff_eq.mpr ((hρ S hS).1 b hb_notX).symm
                    have hrow := (mem_rowStab lam _).mp hstab b
                    have hbr : rowOf lam b = r + 1 := (Finset.mem_filter.mp hbU).2.1
                    simpa [Equiv.Perm.mul_def, hfix, hbr] using hrow
                rw [hlhs0, hrhs0]
            -- Hence ∑_{S ∈ X.powersetCard A.card} tabloidElem (ρ S * t') ∈ dominanceIdeal
            have hsum_dom : (∑ S ∈ X.powersetCard A.card, tabloidElem R lam (ρ S * t')) ∈
                dominanceIdeal R lam := by
              rw [← hie]
              exact Submodule.sum_mem _ fun L' hL' =>
                Submodule.smul_mem _ _ (hE_mem L' hL')
            have hsum_zero : (∑ S ∈ X.powersetCard A.card, mathasElem R lam (ρ S * t')) = 0 := by
              have hq : (∑ S ∈ X.powersetCard A.card, mathasElem R lam (ρ S * t')) =
                  Submodule.Quotient.mk ⟨∑ S ∈ X.powersetCard A.card, tabloidElem R lam (ρ S * t'),
                    Submodule.sum_mem _ fun S _ => Submodule.subset_span ⟨ρ S * t', rfl⟩⟩ := by
                let mkQ := Submodule.mkQ ((dominanceIdeal R lam).comap (permModule R lam).subtype)
                change ∑ S ∈ X.powersetCard A.card,
                    mkQ ⟨tabloidElem R lam (ρ S * t'), Submodule.subset_span ⟨ρ S * t', rfl⟩⟩ =
                  mkQ ⟨∑ S ∈ X.powersetCard A.card, tabloidElem R lam (ρ S * t'),
                    Submodule.sum_mem _ fun S _ => Submodule.subset_span ⟨ρ S * t', rfl⟩⟩
                rw [← map_sum]
                congr 1
                apply Subtype.ext
                simp [AddSubmonoidClass.coe_finsetSum]
              rw [hq, Submodule.Quotient.mk_eq_zero]
              exact hsum_dom
            have hA_mem : A ∈ X.powersetCard A.card := Finset.mem_powersetCard.mpr ⟨hAX, rfl⟩
            rw [← Finset.add_sum_erase _ _ hA_mem, hρA, one_mul] at hsum_zero
            have heq_t' : mathasElem R lam t' =
                - ∑ S ∈ (X.powersetCard A.card).erase A, mathasElem R lam (ρ S * t') :=
              eq_neg_of_add_eq_zero_left hsum_zero
            rw [heq_t']
            apply Submodule.neg_mem
            apply Submodule.sum_mem
            intro S hS
            have hS_ne : S ≠ A := (Finset.mem_erase.mp hS).1
            have hS_mem : S ∈ X.powersetCard A.card := (Finset.mem_erase.mp hS).2
            -- Show rowWeight lam (ρ S * t') < W
            have hWlt : rowWeight lam (ρ S * t') < W := by
              rw [← hW']
              have hρS := hρ S hS_mem
              have hA_lt_B : ∀ a ∈ A, ∀ b ∈ B, t'.symm b < t'.symm a := by
                intro a ha b hb
                have har := (Finset.mem_filter.mp ha).2.1
                have hac := (Finset.mem_filter.mp ha).2.2
                have hbr := (Finset.mem_filter.mp hb).2.1
                have hbc := (Finset.mem_filter.mp hb).2.2
                have h1 : t'.symm b₁ ≤ t'.symm a := by
                  by_cases hca : c = colOf lam a
                  · have : b₁ = a := (box_eq_iff lam b₁ a).mpr ⟨hb₁r.trans har.symm, hb₁c.trans hca⟩
                    subst this; exact le_refl _
                  · exact le_of_lt (hrow_std b₁ a (hb₁r.trans har.symm) (by omega))
                have h2 : t'.symm b ≤ t'.symm b₂ := by
                  by_cases hcb : colOf lam b = c
                  · have : b = b₂ := (box_eq_iff lam b b₂).mpr ⟨hbr.trans hb₂r.symm, hcb.trans hb₂c.symm⟩
                    subst this; exact le_refl _
                  · exact le_of_lt (hrow_std b b₂ (hbr.trans hb₂r.symm) (by omega))
                exact lt_of_le_of_lt h2 (lt_of_lt_of_le hdesc h1)
              have hsum_lt : ∑ b ∈ S, (t'.symm b).val < ∑ b ∈ A, (t'.symm b).val := by
                have hSsub : S ⊆ X := (Finset.mem_powersetCard.mp hS_mem).1
                have hScard : S.card = A.card := (Finset.mem_powersetCard.mp hS_mem).2
                have hcard_eq : (S \ A).card = (A \ S).card := by
                  have h1 := Finset.card_sdiff_add_card_inter S A
                  have h2 := Finset.card_sdiff_add_card_inter A S
                  rw [Finset.inter_comm A S] at h2
                  omega
                have hnonempty : (S \ A).Nonempty := by
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
                  exact hS_ne (Finset.eq_of_subset_of_card_le hemp (le_of_eq hScard.symm))
                have hsplitS : ∑ x ∈ S, (t'.symm x).val =
                    (∑ x ∈ S \ A, (t'.symm x).val) + (∑ x ∈ S ∩ A, (t'.symm x).val) := by
                  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S A), Finset.sdiff_union_inter]
                have hsplitA : ∑ x ∈ A, (t'.symm x).val =
                    (∑ x ∈ A \ S, (t'.symm x).val) + (∑ x ∈ A ∩ S, (t'.symm x).val) := by
                  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A S), Finset.sdiff_union_inter]
                rw [hsplitS, hsplitA, Finset.inter_comm A S]
                have hstrict : ∑ x ∈ S \ A, (t'.symm x).val < ∑ x ∈ A \ S, (t'.symm x).val := by
                  have hsubB : S \ A ⊆ B := fun x hx => by
                    rw [Finset.mem_sdiff] at hx
                    rcases Finset.mem_union.mp (hSsub hx.1) with h | h
                    · exact absurd h hx.2
                    · exact h
                  have hsubA : A \ S ⊆ A := Finset.sdiff_subset
                  let e : { x // x ∈ S \ A } ≃ { x // x ∈ A \ S } :=
                    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard_eq)
                  have hsum_eq : ∑ x ∈ A \ S, (t'.symm x).val =
                      ∑ x ∈ S \ A, (t'.symm (if hx : x ∈ S \ A then (e ⟨x, hx⟩).1 else x)).val := by
                    refine Finset.sum_nbij (fun y => if hy : y ∈ A \ S then (e.symm ⟨y, hy⟩).1 else y)
                      ?_ ?_ ?_ ?_
                    · intro y hy; simp [hy]
                    · intro y₁ hy₁ y₂ hy₂ h
                      simp only [Finset.mem_coe] at hy₁ hy₂
                      simp only [hy₁, hy₂, ↓reduceDIte] at h
                      have := e.symm.injective (Subtype.ext h)
                      exact congrArg Subtype.val this
                    · intro x hx
                      simp only [Finset.mem_coe] at hx
                      refine ⟨(e ⟨x, hx⟩).1, Finset.mem_coe.mpr (e ⟨x, hx⟩).2, ?_⟩
                      simp [(e ⟨x, hx⟩).2]
                    · intro y hy
                      rw [dif_pos hy, dif_pos (e.symm ⟨y, hy⟩).2]
                      simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
                  rw [hsum_eq]
                  apply Finset.sum_lt_sum
                  · intro x hx
                    simp only [hx, ↓reduceDIte]
                    exact le_of_lt (hA_lt_B _ (hsubA (e ⟨x, hx⟩).2) _ (hsubB hx))
                  · obtain ⟨x₀, hx₀⟩ := hnonempty
                    refine ⟨x₀, hx₀, ?_⟩
                    simp only [hx₀, ↓reduceDIte]
                    exact hA_lt_B _ (hsubA (e ⟨x₀, hx₀⟩).2) _ (hsubB hx₀)
                omega
              -- Compare rowWeight lam (ρ S * t') and rowWeight lam t'
              unfold rowWeight
              have hrew : ∑ b : Fin n, ((ρ S * t').symm b).val * (n * n + 1) ^ (n - 1 - rowOf lam b) =
                  ∑ b : Fin n, (t'.symm b).val * (n * n + 1) ^ (n - 1 - rowOf lam (ρ S b)) := by
                refine Finset.sum_nbij (fun b => (ρ S)⁻¹ b) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => (ρ S)⁻¹.injective h)
                  (fun b _ => ⟨ρ S b, Finset.mem_univ _, by simp⟩) ?_
                intro b _
                have h1 : (ρ S * t').symm b = t'.symm ((ρ S)⁻¹ b) := by
                  simp [Equiv.Perm.mul_def]
                rw [h1]; simp
              rw [hrew]
              have hsplit_all : ∀ f : Fin n → ℕ,
                  ∑ b : Fin n, f b = (∑ b ∈ X, f b) + (∑ b ∈ Finset.univ \ X, f b) := by
                intro f
                rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ X)]
              rw [hsplit_all, hsplit_all]
              have hout_eq : ∑ b ∈ Finset.univ \ X,
                    (t'.symm b).val * (n * n + 1) ^ (n - 1 - rowOf lam (ρ S b)) =
                  ∑ b ∈ Finset.univ \ X,
                    (t'.symm b).val * (n * n + 1) ^ (n - 1 - rowOf lam b) := by
                refine Finset.sum_congr rfl fun b hb => ?_
                rw [hρS.1 b (Finset.mem_sdiff.mp hb).2]
              rw [hout_eq]
              apply Nat.add_lt_add_right
              have hlt_n : r + 1 < n := by
                have hsum : (lam.parts.take (r + 1)).sum < n := by
                  have h1 := list_take_succ_sum lam.parts hr1
                  have h2 := list_take_sum_mono lam.parts (show (r + 1) + 1 ≤ lam.parts.length by omega)
                  rw [List.take_length, lam.sum_eq] at h2
                  have hpos := lam.pos (lam.parts[r + 1]'hr1) (List.getElem_mem hr1)
                  omega
                have hlen_le : ∀ k ≤ lam.parts.length, k ≤ (lam.parts.take k).sum := by
                  intro k hk
                  induction k with
                  | zero => simp
                  | succ k' ihk =>
                    rw [list_take_succ_sum lam.parts (by omega)]
                    have hpos := lam.pos (lam.parts[k']'(by omega)) (List.getElem_mem (by omega))
                    have := ihk (by omega)
                    omega
                have := hlen_le (r + 1) (by omega)
                omega
              set P := (n * n + 1) ^ (n - 1 - (r + 1))
              have hpow : (n * n + 1) ^ (n - 1 - r) = (n * n + 1) * P := by
                have hsub : n - 1 - r = (n - 1 - (r + 1)) + 1 := by omega
                rw [hsub, pow_succ']
              have hLHS_X : ∑ b ∈ X, (t'.symm b).val * (n * n + 1) ^ (n - 1 - rowOf lam (ρ S b)) =
                  (∑ b ∈ S, (t'.symm b).val) * ((n * n + 1) * P) +
                  (∑ b ∈ X \ S, (t'.symm b).val) * P := by
                have hSsub : S ⊆ X := (Finset.mem_powersetCard.mp hS_mem).1
                conv_lhs => rw [← Finset.union_sdiff_of_subset hSsub]
                rw [Finset.sum_union Finset.disjoint_sdiff]
                congr 1
                · rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun b hb => ?_
                  have hrow : rowOf lam (ρ S b) = r := (Finset.mem_filter.mp ((hρS.2 b).mp hb)).2.1
                  rw [hrow, hpow]
                · rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun b hb => ?_
                  have hbX : b ∈ X := (Finset.mem_sdiff.mp hb).1
                  have hbnotS : b ∉ S := (Finset.mem_sdiff.mp hb).2
                  have hnotA : ρ S b ∉ A := fun h => hbnotS ((hρS.2 b).mpr h)
                  have hρX : ρ S b ∈ X := by
                    by_contra hnot
                    have h1 := hρS.1 (ρ S b) hnot
                    rw [(ρ S).injective h1] at hnot; exact hnot hbX
                  have hρB : ρ S b ∈ B := by
                    rcases Finset.mem_union.mp hρX with hA | hB
                    · exact absurd hA hnotA
                    · exact hB
                  rw [(Finset.mem_filter.mp hρB).2.1]
              have hRHS_X : ∑ b ∈ X, (t'.symm b).val * (n * n + 1) ^ (n - 1 - rowOf lam b) =
                  (∑ b ∈ A, (t'.symm b).val) * ((n * n + 1) * P) +
                  (∑ b ∈ B, (t'.symm b).val) * P := by
                rw [Finset.sum_union hdisj_AB]
                congr 1
                · rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun b hb => ?_
                  rw [(Finset.mem_filter.mp hb).2.1, hpow]
                · rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun b hb => ?_
                  rw [(Finset.mem_filter.mp hb).2.1]
              rw [hLHS_X, hRHS_X]
              have hbound : ∑ b ∈ X \ S, (t'.symm b).val ≤ n * n := by
                calc ∑ b ∈ X \ S, (t'.symm b).val
                    ≤ ∑ _b ∈ X \ S, n := Finset.sum_le_sum fun b _ => le_of_lt (t'.symm b).2
                  _ = (X \ S).card * n := by simp
                  _ ≤ n * n := Nat.mul_le_mul_right n (by
                      calc (X \ S).card ≤ (Finset.univ : Finset (Fin n)).card :=
                            Finset.card_le_card (Finset.subset_univ _)
                        _ = n := by simp)
              have hPpos : 0 < P := Nat.pow_pos (by omega)
              have h1 : (∑ b ∈ S, (t'.symm b).val) * ((n * n + 1) * P) +
                    (∑ b ∈ X \ S, (t'.symm b).val) * P <
                  ((∑ b ∈ S, (t'.symm b).val) + 1) * ((n * n + 1) * P) := by
                have : (∑ b ∈ X \ S, (t'.symm b).val) * P < (n * n + 1) * P :=
                  Nat.mul_lt_mul_of_pos_right (by omega) hPpos
                calc (∑ b ∈ S, (t'.symm b).val) * ((n * n + 1) * P) +
                      (∑ b ∈ X \ S, (t'.symm b).val) * P
                    < (∑ b ∈ S, (t'.symm b).val) * ((n * n + 1) * P) + (n * n + 1) * P :=
                      Nat.add_lt_add_left this _
                  _ = ((∑ b ∈ S, (t'.symm b).val) + 1) * ((n * n + 1) * P) := by ring
              have h2 : ((∑ b ∈ S, (t'.symm b).val) + 1) * ((n * n + 1) * P) ≤
                  (∑ b ∈ A, (t'.symm b).val) * ((n * n + 1) * P) +
                  (∑ b ∈ B, (t'.symm b).val) * P := by
                have hleA : (∑ b ∈ S, (t'.symm b).val) + 1 ≤ ∑ b ∈ A, (t'.symm b).val := hsum_lt
                calc ((∑ b ∈ S, (t'.symm b).val) + 1) * ((n * n + 1) * P)
                    ≤ (∑ b ∈ A, (t'.symm b).val) * ((n * n + 1) * P) :=
                      Nat.mul_le_mul_right _ hleA
                  _ ≤ _ := Nat.le_add_right _ _
              exact lt_of_lt_of_le h1 h2
            exact ih (rowWeight lam (ρ S * t')) hWlt (ρ S * t') rfl
      exact haux (rowWeight lam t) t rfl
    | zero =>
      have : (Submodule.Quotient.mk ⟨0, Submodule.zero_mem _⟩ : mathasSpecht R lam) = 0 := rfl
      rw [this]; exact Submodule.zero_mem _
    | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
      have : (Submodule.Quotient.mk ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂⟩ : mathasSpecht R lam) =
          Submodule.Quotient.mk ⟨y₁, hy₁⟩ + Submodule.Quotient.mk ⟨y₂, hy₂⟩ := rfl
      rw [this]; exact Submodule.add_mem _ (ih₁ trivial) (ih₂ trivial)
    | smul c y hy ih =>
      have : (Submodule.Quotient.mk ⟨c • y, Submodule.smul_mem _ c hy⟩ : mathasSpecht R lam) =
          c • Submodule.Quotient.mk ⟨y, hy⟩ := rfl
      rw [this]; exact Submodule.smul_mem _ c (ih trivial)

/-! ### Section 8: Canonical Duality `Φ`, Characteristic-0 Isomorphism `Ψ`, and `ZMod 3` Counterexample -/

private lemma exists_finset_repr_of_span_eq_top {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    {α : Type*} [Fintype α] (v : α → M)
    (hspan : Submodule.span R (Set.range v) = ⊤) (x : M) :
    ∃ c : α → R, x = ∑ a : α, c a • v a := by
  classical
  have hx : x ∈ Submodule.span R (Set.range v) := by rw [hspan]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩
    refine ⟨fun b => if b = a then 1 else 0, ?_⟩
    simp
  | zero =>
    exact ⟨0, by simp⟩
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, rfl⟩
    rcases ih₂ with ⟨c₂, rfl⟩
    refine ⟨c₁ + c₂, ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | smul r y _ ih =>
    rcases ih with ⟨c, rfl⟩
    refine ⟨fun a => r * c a, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [mul_smul]

private noncomputable def pairingLinearMap (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) :
    mathasSpecht R lam →ₗ[R] (jamesSpecht R lam →ₗ[R] R) :=
  Submodule.liftQ ((dominanceIdeal R lam).comap (permModule R lam).subtype)
    { toFun := fun b =>
        { toFun := fun a => tabloidPairing R lam a.1 b.1
          map_add' := fun a₁ a₂ => tabloidPairing_add_left lam a₁.1 a₂.1 b.1
          map_smul' := fun r a => tabloidPairing_smul_left lam r a.1 b.1 }
      map_add' := fun b₁ b₂ => by
        ext a; exact tabloidPairing_add_right lam a.1 b₁.1 b₂.1
      map_smul' := fun r b => by
        ext a; exact tabloidPairing_smul_right lam r a.1 b.1 }
    (by
      intro b hb
      rw [LinearMap.mem_ker]
      ext a
      exact tabloidPairing_eq_zero_of_mem_dominanceIdeal lam a.2 b.2 hb)

private lemma pairingLinearMap_mk (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n)
    (b : permModule R lam) (a : jamesSpecht R lam) :
    pairingLinearMap R lam (Submodule.Quotient.mk b) a = tabloidPairing R lam a.1 b.1 := rfl

private lemma jamesSpecht_linearIndependent (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) :
    LinearIndependent R (fun s : StdTableau lam => jamesElem R lam s.1) := by
  classical
  refine unitriangular_linearIndependent
    (fun s t : StdTableau lam => tableauDom lam t.1 s.1)
    (fun s => tableauDom_refl lam s.1)
    (fun a b c h1 h2 => tableauDom_trans lam h2 h1)
    (fun a b h1 h2 => tableauDom_antisymm lam h2 h1)
    (fun s : StdTableau lam => jamesElem R lam s.1)
    (fun t : StdTableau lam => pairingLinearMap R lam (mathasElem R lam t.1))
    (fun s => tabloidPairing_polytabloid_tabloidElem_self lam s.1)
    (fun t s hne => tableauDom_of_tabloidPairing_ne_zero lam s t hne)

private lemma mathasSpecht_linearIndependent (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) :
    LinearIndependent R (fun t : StdTableau lam => mathasElem R lam t.1) := by
  classical
  refine unitriangular_linearIndependent
    (fun t s : StdTableau lam => tableauDom lam t.1 s.1)
    (fun t => tableauDom_refl lam t.1)
    (fun a b c h1 h2 => tableauDom_trans lam h1 h2)
    (fun a b h1 h2 => tableauDom_antisymm lam h1 h2)
    (fun t : StdTableau lam => mathasElem R lam t.1)
    (fun s : StdTableau lam =>
      { toFun := fun x => pairingLinearMap R lam x (jamesElem R lam s.1)
        map_add' := fun x y => by simp
        map_smul' := fun r x => by simp })
    (fun s => tabloidPairing_polytabloid_tabloidElem_self lam s.1)
    (fun s t hne => tableauDom_of_tabloidPairing_ne_zero lam s t hne)

private lemma pairingLinearMap_bijective (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) :
    Function.Bijective (pairingLinearMap R lam) := by
  classical
  let P : StdTableau lam → StdTableau lam → R :=
    fun s t => tabloidPairing R lam (polytabloid R lam s.1) (tabloidElem R lam t.1)
  have hbij := unitriangular_bijective
    (fun t s : StdTableau lam => tableauDom lam t.1 s.1)
    (fun t => tableauDom_refl lam t.1)
    (fun a b c h1 h2 => tableauDom_trans lam h1 h2)
    (fun a b h1 h2 => tableauDom_antisymm lam h1 h2)
    P
    (fun s => tabloidPairing_polytabloid_tabloidElem_self lam s.1)
    (fun s t hne => tableauDom_of_tabloidPairing_ne_zero lam s t hne)
  constructor
  · -- Injective
    intro x₁ x₂ hx
    have hdiff : pairingLinearMap R lam (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    rcases exists_finset_repr_of_span_eq_top
      (fun t : StdTableau lam => mathasElem R lam t.1)
      (mathasSpecht_span_std lam) (x₁ - x₂) with ⟨c, hc⟩
    have hc0 : c = 0 := by
      apply hbij.1
      funext s
      have hs : pairingLinearMap R lam (x₁ - x₂) (jamesElem R lam s.1) = 0 := by
        rw [hdiff]; rfl
      rw [hc, map_sum, LinearMap.sum_apply] at hs
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hs
      have hhs : ∑ t : StdTableau lam, c t * P s t = 0 := by
        simpa only [P, mathasElem, jamesElem, pairingLinearMap_mk] using hs
      simpa using hhs
    rw [hc0] at hc
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hc
    exact sub_eq_zero.mp hc
  · -- Surjective
    intro φ
    rcases hbij.2 (fun s : StdTableau lam => φ (jamesElem R lam s.1)) with ⟨c, hc⟩
    refine ⟨∑ t : StdTableau lam, c t • mathasElem R lam t.1, ?_⟩
    ext a
    rcases exists_finset_repr_of_span_eq_top
      (fun s : StdTableau lam => jamesElem R lam s.1)
      (jamesSpecht_span_std lam) a with ⟨d, rfl⟩
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [LinearMap.sum_apply]
    have hcs := congrFun hc s
    simpa only [P, mathasElem, jamesElem, pairingLinearMap_mk, LinearMap.smul_apply, smul_eq_mul] using hcs

private noncomputable def coordEquivOfBasis {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    {α : Type*} [Fintype α] (v : α → M)
    (hli : LinearIndependent R v) (hspan : Submodule.span R (Set.range v) = ⊤) :
    (α → R) ≃ₗ[R] M :=
  LinearEquiv.ofBijective
    { toFun := fun c => ∑ a : α, c a • v a
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    ⟨by
      intro c₁ c₂ h
      have hsub : ∑ a : α, (c₁ a - c₂ a) • v a = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr h
      have h0 := (Fintype.linearIndependent_iff.mp hli) (fun a => c₁ a - c₂ a) hsub
      funext a
      exact sub_eq_zero.mp (h0 a),
     fun x => by
      rcases exists_finset_repr_of_span_eq_top v hspan x with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩⟩

private lemma fin_linearMap_surjective_of_injective :
    ∀ {m : ℕ} (f : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ)),
      Function.Injective f → Function.Surjective f := by
  intro m
  induction m with
  | zero =>
    intro f _ y
    exact ⟨fun i => Fin.elim0 i, funext fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro f hf
    let e0 : Fin (m + 1) → ℚ := fun i => if i = 0 then 1 else 0
    have hfe0_ne : f e0 ≠ 0 := fun h => by
      have h0 : e0 = 0 := hf (by rw [h, map_zero])
      have := congrFun h0 0
      simp [e0] at this
    have hex_j : ∃ j : Fin (m + 1), f e0 j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hfe0_ne (funext hall)
    rcases hex_j with ⟨j₀, hj₀⟩
    -- Swap coordinate j₀ with 0 on the codomain so that (g e0) 0 ≠ 0
    let sw : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j₀
    let swLin : (Fin (m + 1) → ℚ) ≃ₗ[ℚ] (Fin (m + 1) → ℚ) :=
      { toFun := fun y i => y (sw i)
        invFun := fun y i => y (sw i)
        left_inv := fun y => funext fun i => by simp [sw]
        right_inv := fun y => funext fun i => by simp [sw]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let g : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin (m + 1) → ℚ) := swLin.toLinearMap.comp f
    have hg_inj : Function.Injective g := swLin.injective.comp hf
    have hge0 : g e0 0 ≠ 0 := by
      change f e0 (sw 0) ≠ 0
      simpa [sw] using hj₀
    -- Define the reduced map g' : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) by eliminating coord 0
    let lift : (Fin m → ℚ) →ₗ[ℚ] (Fin (m + 1) → ℚ) :=
      { toFun := fun x => Fin.cons 0 x
        map_add' := fun x₁ x₂ => by ext i; cases i using Fin.cases <;> simp
        map_smul' := fun r x => by ext i; cases i using Fin.cases <;> simp }
    let proj : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
      { toFun := fun y i => y i.succ - (y 0 / g e0 0) * g e0 i.succ
        map_add' := fun y₁ y₂ => by
          ext i; simp only [Pi.add_apply]; ring
        map_smul' := fun r y => by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    let g' : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) := proj.comp (g.comp lift)
    have hg'_inj : Function.Injective g' := by
      intro x₁ x₂ h
      have hdiff : g' (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
      set c := g (lift (x₁ - x₂)) 0 / g e0 0
      have hzero : g (lift (x₁ - x₂) - c • e0) = 0 := by
        ext i
        cases i using Fin.cases with
        | zero =>
          simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c]
          rw [div_mul_cancel₀ _ hge0, sub_self]
        | succ k =>
          have hk := congrFun hdiff k
          simp only [g', LinearMap.comp_apply, proj, LinearMap.coe_mk, AddHom.coe_mk,
            map_sub, Pi.sub_apply, Pi.zero_apply] at hk
          simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c]
          rw [sub_div, ← hk]; ring
      have harg : lift (x₁ - x₂) - c • e0 = 0 := hg_inj (by rw [hzero, map_zero])
      ext k
      have hk := congrFun harg k.succ
      simp [lift, e0] at hk
      exact sub_eq_zero.mp hk
    have hg'_surj : Function.Surjective g' := ih g' hg'_inj
    -- Lift surjectivity back to g, then to f
    intro y
    set z := swLin y
    rcases hg'_surj (proj z) with ⟨x, hx⟩
    set c := (z 0 - g (lift x) 0) / g e0 0
    refine ⟨lift x + c • e0, ?_⟩
    apply swLin.injective
    change g (lift x + c • e0) = z
    ext i
    cases i using Fin.cases with
    | zero =>
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
      rw [div_mul_cancel₀ _ hge0]
      ring
    | succ k =>
      have hk := congrFun hx k
      simp only [g', LinearMap.comp_apply, proj, LinearMap.coe_mk, AddHom.coe_mk] at hk
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
      have hdiv : (z 0 - g (lift x) 0) / g e0 0 = z 0 / g e0 0 - g (lift x) 0 / g e0 0 := sub_div _ _ _
      rw [hdiv]
      calc g (lift x) k.succ + (z 0 / g e0 0 - g (lift x) 0 / g e0 0) * g e0 k.succ
          = (g (lift x) k.succ - g (lift x) 0 / g e0 0 * g e0 k.succ) + z 0 / g e0 0 * g e0 k.succ := by ring
        _ = (z k.succ - z 0 / g e0 0 * g e0 k.succ) + z 0 / g e0 0 * g e0 k.succ := by rw [hk]
        _ = z k.succ := by ring

private lemma jamesSpecht_rat_equiv (n : ℕ) (lam : Partition n) :
    ∃ Ψ : jamesSpecht ℚ lam ≃ₗ[ℚ] mathasSpecht ℚ lam,
      (∀ (a : jamesSpecht ℚ lam) (ha : a.1 ∈ permModule ℚ lam),
        Ψ a = Submodule.Quotient.mk ⟨a.1, ha⟩) ∧
      (∀ (a : jamesSpecht ℚ lam) (g : Equiv.Perm (Fin n))
          (ha : rightMul ℚ g a.1 ∈ jamesSpecht ℚ lam)
          (hM : rightMul ℚ g a.1 ∈ permModule ℚ lam),
        Ψ ⟨rightMul ℚ g a.1, ha⟩ = Submodule.Quotient.mk ⟨rightMul ℚ g a.1, hM⟩) := by
  classical
  let Ψ_lin : jamesSpecht ℚ lam →ₗ[ℚ] mathasSpecht ℚ lam :=
    { toFun := fun a => Submodule.Quotient.mk ⟨a.1, jamesSpecht_le_permModule lam a.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΨ_inj : Function.Injective Ψ_lin := by
    intro a₁ a₂ h
    have hdiff : Ψ_lin (a₁ - a₂) = 0 := by rw [map_sub, h, sub_self]
    have hdom : (a₁ - a₂).1 ∈ dominanceIdeal ℚ lam :=
      (Submodule.Quotient.mk_eq_zero ((dominanceIdeal ℚ lam).comap (permModule ℚ lam).subtype)).mp hdiff
    have hpair0 : tabloidPairing ℚ lam (a₁ - a₂).1 (a₁ - a₂).1 = 0 :=
      tabloidPairing_eq_zero_of_mem_dominanceIdeal lam (a₁ - a₂).2
        (jamesSpecht_le_permModule lam (a₁ - a₂).2) hdom
    unfold tabloidPairing at hpair0
    have hrow_zero : ∀ w : Equiv.Perm (Fin n), IsRowStandard lam w →
        (a₁ - a₂).1.coeff w = 0 := by
      intro w hw
      have hterm0 : (a₁ - a₂).1.coeff w * (a₁ - a₂).1.coeff w = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => mul_self_nonneg _)).mp hpair0 w
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
      exact mul_self_eq_zero.mp hterm0
    have hall_zero : (a₁ - a₂).1 = 0 := by
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro u
      rcases existsUnique_rowStandard lam u with ⟨w, ⟨hstd, hσ⟩, _⟩
      have h1 := permModule_coeff_rowStab lam (jamesSpecht_le_permModule lam (a₁ - a₂).2) hσ u
      have hw_eq : (w * u⁻¹) * u = w := by simp [mul_assoc]
      rw [hw_eq] at h1
      change (a₁ - a₂).1.coeff u = 0
      rw [← h1, hrow_zero w hstd]
    exact sub_eq_zero.mp (Subtype.ext hall_zero)
  have hΨ_surj : Function.Surjective Ψ_lin := by
    let e₁ : (StdTableau lam → ℚ) ≃ₗ[ℚ] jamesSpecht ℚ lam :=
      coordEquivOfBasis _ (jamesSpecht_linearIndependent ℚ lam) (jamesSpecht_span_std lam)
    let e₂ : (StdTableau lam → ℚ) ≃ₗ[ℚ] mathasSpecht ℚ lam :=
      coordEquivOfBasis _ (mathasSpecht_linearIndependent ℚ lam) (mathasSpecht_span_std lam)
    let eqv := Fintype.equivFin (StdTableau lam)
    let e₃ : (Fin (Fintype.card (StdTableau lam)) → ℚ) ≃ₗ[ℚ] (StdTableau lam → ℚ) :=
      { toFun := fun c s => c (eqv s)
        invFun := fun c i => c (eqv.symm i)
        left_inv := fun c => funext fun i => by simp
        right_inv := fun c => funext fun s => by simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let f : (Fin (Fintype.card (StdTableau lam)) → ℚ) →ₗ[ℚ]
        (Fin (Fintype.card (StdTableau lam)) → ℚ) :=
      e₃.symm.toLinearMap.comp (e₂.symm.toLinearMap.comp (Ψ_lin.comp (e₁.toLinearMap.comp e₃.toLinearMap)))
    have hf_inj : Function.Injective f :=
      e₃.symm.injective.comp (e₂.symm.injective.comp (hΨ_inj.comp (e₁.injective.comp e₃.injective)))
    have hf_surj : Function.Surjective f := fin_linearMap_surjective_of_injective f hf_inj
    intro y
    rcases hf_surj (e₃.symm (e₂.symm y)) with ⟨c, hc⟩
    refine ⟨e₁ (e₃ c), ?_⟩
    have h1 := congrArg (fun z => e₂ (e₃ z)) hc
    simpa [f] using h1
  refine ⟨LinearEquiv.ofBijective Ψ_lin ⟨hΨ_inj, hΨ_surj⟩, ?_, ?_⟩
  · intro a ha; rfl
  · intro a g ha hM; rfl

private def partition3 : Partition 3 where
  parts := [3]
  pos := by simp
  sorted := by simp
  sum_eq := rfl

private lemma partition3_dominates_21 : partition3.dominates partition21 := by
  intro k
  match k with
  | 0 => simp [partition3, partition21]
  | 1 => simp [partition3, partition21]
  | k + 2 => simp [partition3, partition21]

private lemma partition3_ne_21 : partition3 ≠ partition21 := by
  intro h
  have := congrArg Partition.parts h
  simp [partition3, partition21] at this

private lemma zmod3_counterexample :
    ¬ ∃ Ψ : jamesSpecht (ZMod 3) partition21 ≃ₗ[ZMod 3] mathasSpecht (ZMod 3) partition21,
      ∀ (a : jamesSpecht (ZMod 3) partition21) (g : Equiv.Perm (Fin 3))
          (ha : rightMul (ZMod 3) g a.1 ∈ jamesSpecht (ZMod 3) partition21)
          (b : permModule (ZMod 3) partition21)
          (hb : rightMul (ZMod 3) g b.1 ∈ permModule (ZMod 3) partition21),
        Ψ a = Submodule.Quotient.mk b →
          Ψ ⟨rightMul (ZMod 3) g a.1, ha⟩ = Submodule.Quotient.mk ⟨rightMul (ZMod 3) g b.1, hb⟩ := by
  rintro ⟨Ψ, hΨ_eq⟩
  have hrowStab21 : ∀ w : Equiv.Perm (Fin 3), w ∈ rowStab partition21 ↔ w = 1 ∨ w = Equiv.swap 0 1 := by
    intro w
    rw [mem_rowStab]
    constructor
    · intro h
      have h2 : w 2 = 2 := by
        have h2r := h 2
        generalize hw2 : w 2 = y
        fin_cases y
        · rw [hw2] at h2r; exact absurd h2r (by decide)
        · rw [hw2] at h2r; exact absurd h2r (by decide)
        · rfl
      generalize hw0 : w 0 = y0
      fin_cases y0
      · left; apply Equiv.ext; intro x; fin_cases x
        · exact hw0
        · have hne0 : w 1 ≠ 0 := fun h0 => by have := w.injective (h0.trans hw0.symm); exact absurd this (by decide)
          have hne2 : w 1 ≠ 2 := fun h0 => by have := w.injective (h0.trans h2.symm); exact absurd this (by decide)
          generalize hw1 : w 1 = y1; fin_cases y1
          · exact absurd hw1 hne0
          · exact hw1
          · exact absurd hw1 hne2
        · exact h2
      · right; apply Equiv.ext; intro x; fin_cases x
        · exact hw0
        · have hne1 : w 1 ≠ 1 := fun h0 => by have := w.injective (h0.trans hw0.symm); exact absurd this (by decide)
          have hne2 : w 1 ≠ 2 := fun h0 => by have := w.injective (h0.trans h2.symm); exact absurd this (by decide)
          generalize hw1 : w 1 = y1; fin_cases y1
          · exact hw1.trans (by decide)
          · exact absurd hw1 hne1
          · exact absurd hw1 hne2
        · exact h2.trans (by decide)
      · exfalso; have := w.injective (hw0.trans h2.symm); exact absurd this (by decide)
    · rintro (rfl | rfl) b <;> fin_cases b <;> decide
  have hcolStab21 : ∀ w : Equiv.Perm (Fin 3), w ∈ colStab partition21 ↔ w = 1 ∨ w = Equiv.swap 0 2 := by
    intro w
    rw [mem_colStab]
    constructor
    · intro h
      have h1 : w 1 = 1 := by
        have h1c := h 1
        generalize hw1 : w 1 = y
        fin_cases y
        · rw [hw1] at h1c; exact absurd h1c (by decide)
        · rfl
        · rw [hw1] at h1c; exact absurd h1c (by decide)
      generalize hw0 : w 0 = y0
      fin_cases y0
      · left; apply Equiv.ext; intro x; fin_cases x
        · exact hw0
        · exact h1
        · have hne0 : w 2 ≠ 0 := fun h0 => by have := w.injective (h0.trans hw0.symm); exact absurd this (by decide)
          have hne1 : w 2 ≠ 1 := fun h0 => by have := w.injective (h0.trans h1.symm); exact absurd this (by decide)
          generalize hw2 : w 2 = y2; fin_cases y2
          · exact absurd hw2 hne0
          · exact absurd hw2 hne1
          · exact hw2
      · exfalso; have := w.injective (hw0.trans h1.symm); exact absurd this (by decide)
      · right; apply Equiv.ext; intro x; fin_cases x
        · exact hw0
        · exact h1.trans (by decide)
        · have hne2 : w 2 ≠ 2 := fun h0 => by have := w.injective (h0.trans hw0.symm); exact absurd this (by decide)
          have hne1 : w 2 ≠ 1 := fun h0 => by have := w.injective (h0.trans h1.symm); exact absurd this (by decide)
          generalize hw2 : w 2 = y2; fin_cases y2
          · exact hw2.trans (by decide)
          · exact absurd hw2 hne1
          · exact absurd hw2 hne2
    · rintro (rfl | rfl) b <;> fin_cases b <;> decide
  have hcolStab_eq : colStab partition21 = {1, Equiv.swap 0 2} := by
    ext w; simp [hcolStab21]
  have hcoeff_poly : ∀ t w : Equiv.Perm (Fin 3),
      (polytabloid (ZMod 3) partition21 t).coeff w =
        (if w * t⁻¹ ∈ rowStab partition21 then (1 : ZMod 3) else 0) -
        (if w * (Equiv.swap 0 2 * t)⁻¹ ∈ rowStab partition21 then (1 : ZMod 3) else 0) := by
    intro t w
    rw [polytabloid_eq_sum, hcolStab_eq,
      Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 2)]
    simp only [map_one, Units.val_one, Int.cast_one, one_smul, one_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2), Units.val_neg, Int.cast_neg,
      neg_smul, ← sub_eq_add_neg]
    change (tabloidElem (ZMod 3) partition21 t).coeff w -
      (tabloidElem (ZMod 3) partition21 (Equiv.swap 0 2 * t)).coeff w = _
    rw [coeff_tabloidElem, coeff_tabloidElem]
  let v : jamesSpecht (ZMod 3) partition21 :=
    jamesElem (ZMod 3) partition21 1 + jamesElem (ZMod 3) partition21 (Equiv.swap 1 2)
  have hv_coeff : ∀ w : Equiv.Perm (Fin 3), v.1.coeff w = 1 := by
    intro w
    have hv1 : v.1 = polytabloid (ZMod 3) partition21 1 +
        polytabloid (ZMod 3) partition21 (Equiv.swap 1 2) := rfl
    rw [hv1]
    change (polytabloid (ZMod 3) partition21 1).coeff w +
      (polytabloid (ZMod 3) partition21 (Equiv.swap 1 2)).coeff w = 1
    rw [hcoeff_poly 1 w, hcoeff_poly (Equiv.swap 1 2) w]
    simp only [hrowStab21]
    -- Every w ∈ S_3 is classified by w.symm 2 ∈ {0, 1, 2}
    have hmem_iff : ∀ u t : Equiv.Perm (Fin 3),
        (u * t⁻¹ = 1 ∨ u * t⁻¹ = Equiv.swap 0 1) ↔ u.symm 2 = t.symm 2 := by
      intro u t
      rw [← hrowStab21, mem_rowStab]
      constructor
      · intro h
        have h2 := h 2
        have h2' : (u * t⁻¹) 2 = 2 := by
          generalize hx : (u * t⁻¹) 2 = y; fin_cases y
          · rw [hx] at h2; exact absurd h2 (by decide)
          · rw [hx] at h2; exact absurd h2 (by decide)
          · rfl
        have h3 : u (t⁻¹ 2) = 2 := by simpa [Equiv.Perm.mul_def] using h2'
        have := congrArg u.symm h3
        simpa using this.symm
      · intro h b
        have hu2 : u (t⁻¹ 2) = 2 := by
          have := congrArg u h
          simpa using this.symm
        have h2 : (u * t⁻¹) 2 = 2 := by simpa [Equiv.Perm.mul_def] using hu2
        fin_cases b
        · have hne2 : (u * t⁻¹) 0 ≠ 2 := fun h0 => by have := (u * t⁻¹).injective (h0.trans h2.symm); omega
          change rowOf partition21 ((u * t⁻¹) 0) = rowOf partition21 0
          generalize hx : (u * t⁻¹) 0 = y; fin_cases y
          · decide
          · decide
          · exact absurd hx hne2
        · have hne2 : (u * t⁻¹) 1 ≠ 2 := fun h0 => by have := (u * t⁻¹).injective (h0.trans h2.symm); omega
          change rowOf partition21 ((u * t⁻¹) 1) = rowOf partition21 1
          generalize hx : (u * t⁻¹) 1 = y; fin_cases y
          · decide
          · decide
          · exact absurd hx hne2
        · simp [h2]
    simp only [hmem_iff]
    have h1 : (1 : Equiv.Perm (Fin 3)).symm 2 = 2 := rfl
    have h2 : (Equiv.swap (0 : Fin 3) 2 * 1).symm 2 = 0 := by decide
    have h3 : (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 := by decide
    have h4 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2).symm 2 = 0 := by decide
    rw [h1, h2, h3, h4]
    generalize hws : w.symm 2 = _fc12; fin_cases _fc12 <;> decide
  have hv_ne : v ≠ 0 := by
    intro h0
    have := hv_coeff 1
    rw [h0] at this
    change (0 : MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))).coeff 1 = 1 at this
    simp at this
  have hv_rightMul : ∀ g : Equiv.Perm (Fin 3), rightMul (ZMod 3) g v.1 = v.1 := by
    intro g
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro w
    unfold rightMul
    rw [coeff_single_mul, hv_coeff, hv_coeff]
  -- Every element of dominanceIdeal (ZMod 3) partition21 has constant coefficients
  have hdom_const : ∀ h ∈ dominanceIdeal (ZMod 3) partition21,
      ∀ w₁ w₂ : Equiv.Perm (Fin 3), h.coeff w₁ = h.coeff w₂ := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨μ, u, s, hdom, hne, rfl⟩
      have hμ_eq : μ = partition3 := by
        cases hparts : μ.parts with
        | nil => have := μ.sum_eq; rw [hparts] at this; simp at this
        | cons a l =>
          have ha_pos : 0 < a := μ.pos a (by rw [hparts]; simp)
          have hdom1 := hdom 1
          simp [hparts, partition21] at hdom1
          have hsum := μ.sum_eq
          rw [hparts, List.sum_cons] at hsum
          have ha_le3 : a ≤ 3 := by omega
          by_cases ha3 : a = 3
          · have hl0 : l.sum = 0 := by omega
            cases l with
            | nil =>
              cases μ with | mk parts pos sorted sum_eq =>
                dsimp only at hparts; subst ha3; subst hparts; rfl
            | cons b l' =>
              have hb := μ.pos b (by rw [hparts]; simp)
              simp at hl0; omega
          · have ha2 : a = 2 := by omega
            have hl1 : l.sum = 1 := by omega
            cases l with
            | nil => simp at hl1
            | cons b l' =>
              have hb := μ.pos b (by rw [hparts]; simp)
              simp at hl1
              have hb1 : b = 1 := by omega
              have hl'0 : l'.sum = 0 := by omega
              cases l' with
              | nil =>
                exfalso; apply hne
                cases μ with | mk parts pos sorted sum_eq =>
                  dsimp only at hparts; subst ha2; subst hb1; subst hparts; rfl
              | cons c l'' =>
                have hc := μ.pos c (by rw [hparts]; simp)
                simp at hl'0; omega
      subst hμ_eq
      have hrow3 : ∀ b : Fin 3, rowOf partition3 b = 0 := by intro b; fin_cases b <;> rfl
      have hstab3 : rowStab partition3 = Finset.univ := by
        ext w; simp [mem_rowStab, hrow3]
      intro w₁ w₂
      rw [mul_assoc, coeff_mul_single_left, coeff_mul_single_left,
        coeff_single_mul, coeff_single_mul, coeff_rowSymm, coeff_rowSymm, hstab3]
      simp
    | zero => intro _ _; rfl
    | add x y _ _ ihx ihy =>
      intro w₁ w₂
      change x.coeff w₁ + y.coeff w₁ = x.coeff w₂ + y.coeff w₂
      rw [ihx w₁ w₂, ihy w₁ w₂]
    | smul r x _ ihx =>
      intro w₁ w₂
      change r * x.coeff w₁ = r * x.coeff w₂
      rw [ihx w₁ w₂]
  -- Apply Ψ to v and derive Ψ v = 0
  rcases Submodule.Quotient.mk_surjective _ (Ψ v) with ⟨b, hb_eq⟩
  have hconst_diff : ∀ g : Equiv.Perm (Fin 3), ∀ w₁ w₂ : Equiv.Perm (Fin 3),
      b.1.coeff (w₁ * g⁻¹) - b.1.coeff w₁ = b.1.coeff (w₂ * g⁻¹) - b.1.coeff w₂ := by
    intro g w₁ w₂
    have ha : rightMul (ZMod 3) g v.1 ∈ jamesSpecht (ZMod 3) partition21 :=
      rightMul_mem_jamesSpecht partition21 v.2 g
    have hb : rightMul (ZMod 3) g b.1 ∈ permModule (ZMod 3) partition21 :=
      rightMul_mem_permModule partition21 b.2 g
    have heq := hΨ_eq v g ha b hb hb_eq.symm
    have hv_sub : (⟨rightMul (ZMod 3) g v.1, ha⟩ : jamesSpecht (ZMod 3) partition21) = v :=
      Subtype.ext (hv_rightMul g)
    rw [hv_sub, ← hb_eq] at heq
    have hsub_zero : (Submodule.Quotient.mk ⟨rightMul (ZMod 3) g b.1 - b.1,
        Submodule.sub_mem _ hb b.2⟩ : mathasSpecht (ZMod 3) partition21) = 0 := by
      have : (Submodule.Quotient.mk ⟨rightMul (ZMod 3) g b.1 - b.1,
          Submodule.sub_mem _ hb b.2⟩ : mathasSpecht (ZMod 3) partition21) =
          Submodule.Quotient.mk ⟨rightMul (ZMod 3) g b.1, hb⟩ - Submodule.Quotient.mk b := rfl
      rw [this, ← heq, sub_self]
    have hmem : rightMul (ZMod 3) g b.1 - b.1 ∈ dominanceIdeal (ZMod 3) partition21 :=
      (Submodule.Quotient.mk_eq_zero ((dominanceIdeal (ZMod 3) partition21).comap (permModule (ZMod 3) partition21).subtype)).mp hsub_zero
    have h := hdom_const _ hmem w₁ w₂
    change (rightMul (ZMod 3) g b.1).coeff w₁ - b.1.coeff w₁ =
      (rightMul (ZMod 3) g b.1).coeff w₂ - b.1.coeff w₂ at h
    unfold rightMul at h
    rw [coeff_single_mul, coeff_single_mul] at h
    exact h
  have hrow_inv : ∀ w₁ w₂ : Equiv.Perm (Fin 3), w₁.symm 2 = w₂.symm 2 →
      b.1.coeff w₁ = b.1.coeff w₂ := by
    intro w₁ w₂ h
    have hmem : w₁ * w₂⁻¹ ∈ rowStab partition21 := by
      rw [mem_rowStab]
      intro x
      have h2 : (w₁ * w₂⁻¹) 2 = 2 := by
        have := congrArg w₁ h
        simpa [Equiv.Perm.mul_def] using this.symm
      fin_cases x
      · have hne2 : (w₁ * w₂⁻¹) 0 ≠ 2 := fun h0 => by have := (w₁ * w₂⁻¹).injective (h0.trans h2.symm); omega
        change rowOf partition21 ((w₁ * w₂⁻¹) 0) = rowOf partition21 0
        generalize hx : (w₁ * w₂⁻¹) 0 = y; fin_cases y
        · decide
        · decide
        · exact absurd hx hne2
      · have hne2 : (w₁ * w₂⁻¹) 1 ≠ 2 := fun h0 => by have := (w₁ * w₂⁻¹).injective (h0.trans h2.symm); omega
        change rowOf partition21 ((w₁ * w₂⁻¹) 1) = rowOf partition21 1
        generalize hx : (w₁ * w₂⁻¹) 1 = y; fin_cases y
        · decide
        · decide
        · exact absurd hx hne2
      · simp [h2]
    have := permModule_coeff_rowStab partition21 b.2 hmem w₂
    simpa [mul_assoc] using this
  -- Compare the 3 tabloid values: c0 = coeff (swap 0 2), c1 = coeff (swap 1 2), c2 = coeff 1
  have h01 : b.1.coeff (Equiv.swap 1 2) = b.1.coeff (Equiv.swap 0 2) := by
    have h := hconst_diff (Equiv.swap 0 1) (Equiv.swap 0 2) 1
    have hA : b.1.coeff (1 * (Equiv.swap 0 1)⁻¹) = b.1.coeff 1 :=
      hrow_inv _ _ (by decide)
    have hB : b.1.coeff (Equiv.swap 0 2 * (Equiv.swap 0 1)⁻¹) = b.1.coeff (Equiv.swap 1 2) :=
      hrow_inv _ _ (by decide)
    rw [hA, hB, sub_self] at h
    exact sub_eq_zero.mp h
  have h12 : b.1.coeff (Equiv.swap 1 2) = b.1.coeff 1 := by
    have h := hconst_diff (Equiv.swap 1 2) 1 (Equiv.swap 0 2)
    have hA : b.1.coeff (Equiv.swap 0 2 * (Equiv.swap 1 2)⁻¹) = b.1.coeff (Equiv.swap 0 2) :=
      hrow_inv _ _ (by decide)
    have hB : b.1.coeff (1 * (Equiv.swap 1 2)⁻¹) = b.1.coeff (Equiv.swap 1 2) :=
      hrow_inv _ _ (by decide)
    rw [hA, hB, sub_self] at h
    exact sub_eq_zero.mp h
  have hb_const : ∀ w : Equiv.Perm (Fin 3), b.1.coeff w = b.1.coeff 1 := by
    intro w
    generalize hws : w.symm 2 = _fc15
    fin_cases _fc15
    · rw [hrow_inv w (Equiv.swap 0 2) (by rw [hws]; decide), ← h01, h12]
    · rw [hrow_inv w (Equiv.swap 1 2) (by rw [hws]; decide), h12]
    · exact hrow_inv w 1 (by rw [hws]; rfl)
  have hb_dom : b.1 ∈ dominanceIdeal (ZMod 3) partition21 := by
    have heq : b.1 = (b.1.coeff 1) • (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : ZMod 3) *
        rowSymm (ZMod 3) partition3 * MonoidAlgebra.single 1 1) := by
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro w
      change b.1.coeff w = b.1.coeff 1 *
        (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : ZMod 3) *
          rowSymm (ZMod 3) partition3 * MonoidAlgebra.single 1 1).coeff w
      have hrow3 : ∀ x : Fin 3, rowOf partition3 x = 0 := by intro x; fin_cases x <;> rfl
      have hstab3 : rowStab partition3 = Finset.univ := by ext u; simp [mem_rowStab, hrow3]
      rw [mul_assoc, coeff_mul_single_left, coeff_single_mul, coeff_rowSymm, hstab3]
      simp [hb_const w]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨partition3, 1, 1, partition3_dominates_21, partition3_ne_21, rfl⟩)
  have hΨv0 : Ψ v = 0 := by
    rw [← hb_eq, Submodule.Quotient.mk_eq_zero]
    exact hb_dom
  exact hv_ne (Ψ.injective (by rw [hΨv0, map_zero]))

end Helpers

theorem main_proof :
    (∀ (R : Type) [CommRing R] (n : ℕ) (lam : Partition n),
      (LinearIndependent R (fun s : StdTableau lam => jamesElem R lam s.1) ∧
        Submodule.span R (Set.range (fun s : StdTableau lam => jamesElem R lam s.1)) = ⊤) ∧
      (LinearIndependent R (fun t : StdTableau lam => mathasElem R lam t.1) ∧
        Submodule.span R (Set.range (fun t : StdTableau lam => mathasElem R lam t.1)) = ⊤) ∧
      (∀ (a : jamesSpecht R lam) (b : permModule R lam),
        b.1 ∈ dominanceIdeal R lam → tabloidPairing R lam a.1 b.1 = 0) ∧
      (∃ Φ : mathasSpecht R lam ≃ₗ[R] (jamesSpecht R lam →ₗ[R] R),
        (∀ (b : permModule R lam) (a : jamesSpecht R lam),
          Φ (Submodule.Quotient.mk b) a = tabloidPairing R lam a.1 b.1) ∧
        (∀ (b : permModule R lam) (a : jamesSpecht R lam) (g : Equiv.Perm (Fin n))
            (hb : rightMul R g b.1 ∈ permModule R lam) (ha : rightMul R g a.1 ∈ jamesSpecht R lam),
          Φ (Submodule.Quotient.mk ⟨rightMul R g b.1, hb⟩) ⟨rightMul R g a.1, ha⟩ =
            Φ (Submodule.Quotient.mk b) a) ∧
        (∀ s : StdTableau lam, Φ (mathasElem R lam s.1) (jamesElem R lam s.1) = 1) ∧
        (∀ s t : StdTableau lam, ¬ tableauDom lam t.1 s.1 →
          Φ (mathasElem R lam t.1) (jamesElem R lam s.1) = 0))) ∧
    (∀ (n : ℕ) (lam : Partition n),
      ∃ Ψ : jamesSpecht ℚ lam ≃ₗ[ℚ] mathasSpecht ℚ lam,
        (∀ (a : jamesSpecht ℚ lam) (ha : a.1 ∈ permModule ℚ lam),
          Ψ a = Submodule.Quotient.mk ⟨a.1, ha⟩) ∧
        (∀ (a : jamesSpecht ℚ lam) (g : Equiv.Perm (Fin n))
            (ha : rightMul ℚ g a.1 ∈ jamesSpecht ℚ lam)
            (hM : rightMul ℚ g a.1 ∈ permModule ℚ lam),
          Ψ ⟨rightMul ℚ g a.1, ha⟩ = Submodule.Quotient.mk ⟨rightMul ℚ g a.1, hM⟩)) ∧
    (¬ ∃ Ψ : jamesSpecht (ZMod 3) partition21 ≃ₗ[ZMod 3] mathasSpecht (ZMod 3) partition21,
      ∀ (a : jamesSpecht (ZMod 3) partition21) (g : Equiv.Perm (Fin 3))
          (ha : rightMul (ZMod 3) g a.1 ∈ jamesSpecht (ZMod 3) partition21)
          (b : permModule (ZMod 3) partition21)
          (hb : rightMul (ZMod 3) g b.1 ∈ permModule (ZMod 3) partition21),
        Ψ a = Submodule.Quotient.mk b →
          Ψ ⟨rightMul (ZMod 3) g a.1, ha⟩ = Submodule.Quotient.mk ⟨rightMul (ZMod 3) g b.1, hb⟩) := by
  refine ⟨?_, jamesSpecht_rat_equiv, zmod3_counterexample⟩
  intro R _ n lam
  refine ⟨⟨jamesSpecht_linearIndependent R lam, jamesSpecht_span_std lam⟩,
    ⟨mathasSpecht_linearIndependent R lam, mathasSpecht_span_std lam⟩,
    fun a b hb => tabloidPairing_eq_zero_of_mem_dominanceIdeal lam a.2 b.2 hb, ?_⟩
  let Φ : mathasSpecht R lam ≃ₗ[R] (jamesSpecht R lam →ₗ[R] R) :=
    LinearEquiv.ofBijective (pairingLinearMap R lam)
      (pairingLinearMap_bijective R lam)
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro b a; rfl
  · intro b a g hb ha
    exact tabloidPairing_rightMul lam (jamesSpecht_le_permModule lam a.2) b.2 g
  · intro s
    exact tabloidPairing_polytabloid_tabloidElem_self lam s.1
  · intro s t hnot
    by_contra hne
    exact hnot (tableauDom_of_tabloidPairing_ne_zero lam s t hne)

end OMA.P_mo_481298

theorem OMA.solution : type_of% @OMA.S_mo_481298.main :=
  OMA.P_mo_481298.main_proof
