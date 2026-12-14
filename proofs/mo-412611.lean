import OMAStatements.S_mo_412611

/-
Crux, the one-square update invariant. For every set S of cells of the
3-by-3 periodic square grid, let T be the triangulation cut along the
lower-left to upper-right diagonals, with sides of length 1 and diagonal
length 3/2 in S and √2 elsewhere. For every cell c outside S, let v be its
lower-left corner and let T' flip just the diagonal of c. Multiplying
lengths at v by √2 gives a discrete metric on T. The two triangles in c
then form the convex quadrilateral with corners (0,0), (5/4,√7/4),
(2,0), (5/4,-√7/4). The flip realizes the same Euclidean face metric
using T', with flipped length √7/2. Multiplying lengths at v in T' by
1/√2 again gives a discrete metric. Its triangles in c form the convex
quadrilateral with corners (0,0), (3/4,√7/4), (3/2,0), (3/4,-√7/4).
Flipping back realizes the S ∪ {c} metric on T. In each flip, the
piecewise affine homeomorphism identifies the planar metric charts
locally at every point outside the vertices, with reflection allowed
for the coordinate charts.

Applying the pinned claim twice in each cell would connect the metrics
with diagonals √2 and 3/2. Their flat tori have square and rhombic
period lattices. A conformal or anticonformal lift to the plane would
be affine. The rhombic lattice has no nonzero period whose quarter
turn is also a period, so such a lift cannot be locally injective.
-/

open OMA.S_mo_412611
open scoped BigOperators

namespace OMA.Mo412611

private def faceEdge {V : Type*} [DecidableEq V] {T : Set (Finset V)}
    {t : Finset V} (ht : t ∈ T) {i j : V} (hi : i ∈ t) (hj : j ∈ t) (hij : i ≠ j) : Edge T :=
  ⟨{i,j}, by simpa [hij], ⟨t, ht, by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hi
    · exact hj⟩⟩

private theorem length_faceEdge {V : Type*} [DecidableEq V] {T : Set (Finset V)}
    (l : Edge T → ℝ) {t : Finset V} (ht : t ∈ T) {i j : V}
    (hi : i ∈ t) (hj : j ∈ t) (hij : i ≠ j) :
    edgeLength l i j = l (faceEdge ht hi hj hij) := by
  classical
  have he : ({i, j} : Finset V).card = 2 ∧ ∃ u ∈ T, ({i, j} : Finset V) ⊆ u :=
    (faceEdge ht hi hj hij).property
  unfold edgeLength
  rw [dif_pos he]
  rfl

private theorem scaled_length_faceEdge {V : Type*} [DecidableEq V] {T : Set (Finset V)}
    (l : Edge T → ℝ) (v : V) (r : ℝ) {t : Finset V} (ht : t ∈ T) {i j : V}
    (hi : i ∈ t) (hj : j ∈ t) (hij : i ≠ j) :
    edgeLength (rescale l v r) i j =
      if v = i ∨ v = j then r * l (faceEdge ht hi hj hij) else l (faceEdge ht hi hj hij) := by
  rw [length_faceEdge _ ht hi hj hij]
  simp [rescale, faceEdge]

private theorem discreteMetric_of_interval {V : Type*} [DecidableEq V] {T : Set (Finset V)}
    {l : Edge T → ℝ} (hl : ∀ e, l e ∈ Set.Icc (1 : ℝ) (3 / 2)) : IsDiscreteMetric l := by
  refine ⟨fun e => zero_lt_one.trans_le (hl e).1, ?_⟩
  intro t ht i hi j hj k hk hij hjk hik
  rw [length_faceEdge _ ht hi hk hik, length_faceEdge _ ht hi hj hij,
    length_faceEdge _ ht hj hk hjk]
  linarith [(hl (faceEdge ht hi hk hik)).2, (hl (faceEdge ht hi hj hij)).1,
    (hl (faceEdge ht hj hk hjk)).1]

private theorem scaled_discreteMetric_of_interval {V : Type*} [DecidableEq V] {T : Set (Finset V)}
    {l : Edge T → ℝ} (hl : ∀ e, l e ∈ Set.Icc (1 : ℝ) (3 / 2)) (v : V)
    {r : ℝ} (hr₁ : 1 ≤ r) (hr₂ : r < 2) : IsDiscreteMetric (rescale l v r) := by
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  refine ⟨fun e => ?_, ?_⟩
  · unfold rescale
    split
    · exact mul_pos hr (zero_lt_one.trans_le (hl e).1)
    · exact zero_lt_one.trans_le (hl e).1
  · intro t ht i hi j hj k hk hij hjk hik
    rw [scaled_length_faceEdge _ _ _ ht hi hk hik, scaled_length_faceEdge _ _ _ ht hi hj hij,
      scaled_length_faceEdge _ _ _ ht hj hk hjk]
    have hlo₁ := (hl (faceEdge ht hi hj hij)).1
    have hlo₂ := (hl (faceEdge ht hj hk hjk)).1
    have hhi := (hl (faceEdge ht hi hk hik)).2
    have hlow₁ : r ≤ r * l (faceEdge ht hi hj hij) := by
      simpa using mul_le_mul_of_nonneg_left hlo₁ hr.le
    have hlow₂ : r ≤ r * l (faceEdge ht hj hk hjk) := by
      simpa using mul_le_mul_of_nonneg_left hlo₂ hr.le
    have hhigh : r * l (faceEdge ht hi hk hik) ≤ r * (3 / 2) :=
      mul_le_mul_of_nonneg_left hhi hr.le
    by_cases hvi : v = i <;> by_cases hvj : v = j <;> by_cases hvk : v = k
    all_goals simp only [hvi, hvj, hvk, hij, hjk, hik, hij.symm, hjk.symm, hik.symm, true_or, or_true, false_or, or_false, if_true, if_false]
    all_goals first | exact (hij (hvi.symm.trans hvj)).elim |
      exact (hjk (hvj.symm.trans hvk)).elim | exact (hik (hvi.symm.trans hvk)).elim |
      nlinarith only [hr₁, hr₂, hlo₁, hlo₂, hhi, hlow₁, hlow₂, hhigh, show r * (3 / 2) = 3 * r / 2 by ring]

private theorem rescale_inverse {V : Type*} [DecidableEq V] {T : Set (Finset V)}
    (l : Edge T → ℝ) (v : V) {r : ℝ} (hr : r ≠ 0) :
    rescale (rescale l v r) v r⁻¹ = l := by
  funext e
  by_cases h : v ∈ e.val
  · simp [rescale, h, ← mul_assoc, inv_mul_cancel₀ hr]
  · simp [rescale, h]

private abbrev GridVertex := Fin 3 × Fin 3

private def east (v : GridVertex) : GridVertex := (v.1 + 1, v.2)
private def north (v : GridVertex) : GridVertex := (v.1, v.2 + 1)
private def northeast (v : GridVertex) : GridVertex := east (north v)

private def diagonal (v : GridVertex) : Finset GridVertex := {v, northeast v}
private def flippedDiagonal (v : GridVertex) : Finset GridVertex := {east v, north v}

private def gridFace (v : GridVertex) : Bool → Bool → Finset GridVertex
  | false, false => {v, east v, northeast v}
  | false, true  => {v, northeast v, north v}
  | true, false  => {v, east v, north v}
  | true, true   => {east v, northeast v, north v}

private def grid (flip : GridVertex → Bool) : Set (Finset GridVertex) :=
  {t | ∃ v b, gridFace v (flip v) b = t}

private theorem card_gridFace (v : GridVertex) (a b : Bool) : (gridFace v a b).card = 3 := by
  revert v a b
  decide

private theorem diagonal_injective : Function.Injective diagonal := by decide

private theorem flippedDiagonal_ne_diagonal (u v : GridVertex) : flippedDiagonal u ≠ diagonal v := by
  revert u v
  decide

private theorem diagonal_subset_gridFace {u v : GridVertex} {a b : Bool} :
    diagonal u ⊆ gridFace v a b ↔ u = v ∧ a = false := by
  revert u v a b
  decide

private theorem flippedDiagonal_subset_gridFace {u v : GridVertex} {a b : Bool} :
    flippedDiagonal u ⊆ gridFace v a b ↔ u = v ∧ a = true := by
  revert u v a b
  decide

private theorem vertex_mem_grid (flip : GridVertex → Bool) (v : GridVertex) :
    ∃ t ∈ grid flip, v ∈ t := by
  refine ⟨gridFace v (flip v) false, ⟨v, false, rfl⟩, ?_⟩
  cases flip v <;> simp [gridFace]

private noncomputable def gridLength (S : Finset GridVertex) (e : Finset GridVertex) : ℝ := by
  classical
  exact if ∃ c ∈ S, diagonal c = e then 3 / 2 else
    if ∃ c, diagonal c = e then Real.sqrt 2 else 1

private noncomputable def afterFlipLength (S : Finset GridVertex) (c : GridVertex)
    (e : Finset GridVertex) : ℝ :=
  if e = flippedDiagonal c then Real.sqrt 7 / 2 else gridLength S e

private theorem gridLength_bounds (S : Finset GridVertex) (e : Finset GridVertex) :
    gridLength S e ∈ Set.Icc (1 : ℝ) (3 / 2) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  have hlow : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  unfold gridLength
  split
  · constructor <;> norm_num
  · split
    · exact ⟨hlow, hhi⟩
    · constructor <;> norm_num

private theorem afterFlipLength_bounds (S : Finset GridVertex) (c : GridVertex)
    (e : Finset GridVertex) : afterFlipLength S c e ∈ Set.Icc (1 : ℝ) (3 / 2) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have hp := Real.sqrt_nonneg 7
  unfold afterFlipLength
  split
  · constructor <;> nlinarith
  · exact gridLength_bounds S e

private theorem gridLength_insert_of_ne (S : Finset GridVertex) (c : GridVertex)
    {e : Finset GridVertex} (he : e ≠ diagonal c) :
    gridLength (insert c S) e = gridLength S e := by
  unfold gridLength
  congr 1
  simp [Finset.mem_insert, or_and_right, exists_or, he.symm]

private theorem gridLength_eq_diagonal (S : Finset GridVertex) (c : GridVertex) :
    gridLength S (diagonal c) = if c ∈ S then 3 / 2 else Real.sqrt 2 := by
  unfold gridLength
  simp [diagonal_injective.eq_iff]


section Pivot

variable {V : Type*} [DecidableEq V]

private theorem coord_nonneg {t : Finset V} {p : V → ℝ}
    (hp : CoordinatesIn t p) (i : V) : 0 ≤ p i := by
  by_cases h : i ∈ t
  · exact hp.1 i h
  · rw [hp.2.1 i h]

private theorem coord_mono {t u : Finset V} {p : V → ℝ}
    (hp : CoordinatesIn t p) (h : t ⊆ u) : CoordinatesIn u p := by
  refine ⟨fun i _ => coord_nonneg hp i, fun i hi => hp.2.1 i (fun hit => hi (h hit)), ?_⟩
  rw [← Finset.sum_subset h (fun i _ hi => hp.2.1 i hi)]
  exact hp.2.2

private theorem coord_restrict {t u : Finset V} {p : V → ℝ}
    (hp : CoordinatesIn t p) (h : u ⊆ t) (hz : ∀ i ∈ t, i ∉ u → p i = 0) :
    CoordinatesIn u p := by
  refine ⟨fun i _ => coord_nonneg hp i, fun i hi => ?_, ?_⟩
  · by_cases ht : i ∈ t
    · exact hz i ht hi
    · exact hp.2.1 i ht
  · rw [Finset.sum_subset h hz]
    exact hp.2.2

private def pointWeight (a : V) (i : V) : ℝ := if i = a then 1 else 0

private noncomputable def pivotMass (a b : V) (s : ℝ) (p : V → ℝ) : ℝ :=
  min (p a / (1 - s)) (p b / s)

private noncomputable def pivot (a b c d : V) (s t : ℝ) (p : V → ℝ) (i : V) : ℝ :=
  p i - pivotMass a b s p * ((1 - s) * pointWeight a i + s * pointWeight b i) +
    pivotMass a b s p * ((1 - t) * pointWeight c i + t * pointWeight d i)

private theorem continuous_pivot (a b c d : V) (s t : ℝ) :
    Continuous (pivot a b c d s t) := by
  apply continuous_pi
  intro i
  unfold pivot pivotMass
  fun_prop

private theorem pivotMass_eq_zero {a b : V} {s : ℝ} {p : V → ℝ}
    (hs : 0 < s) (hs' : s < 1) (hp : ∀ i, 0 ≤ p i) (hz : p a = 0 ∨ p b = 0) :
    pivotMass a b s p = 0 := by
  rcases hz with h | h
  · simp [pivotMass, h, min_eq_left (div_nonneg (hp b) hs.le)]
  · have hm : 0 ≤ p a / (1 - s) := div_nonneg (hp a) (by linarith)
    simp [pivotMass, h, min_eq_right hm]

private theorem pivot_eq_of_zero {a b c d : V} {s t : ℝ} {p : V → ℝ}
    (hs : 0 < s) (hs' : s < 1) (hp : ∀ i, 0 ≤ p i) (hz : p a = 0 ∨ p b = 0) :
    pivot a b c d s t p = p := by
  funext i
  simp [pivot, pivotMass_eq_zero hs hs' hp hz]

private theorem pivot_eval₁ {a b c d : V} {s t : ℝ} {p : V → ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    pivot a b c d s t p a = p a - pivotMass a b s p * (1 - s) := by
  simp [pivot, pointWeight, hab, hac, had]

private theorem pivot_eval₂ {a b c d : V} {s t : ℝ} {p : V → ℝ}
    (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d) :
    pivot a b c d s t p b = p b - pivotMass a b s p * s := by
  simp [pivot, pointWeight, hab.symm, hbc, hbd]

private theorem pivot_eval₃ {a b c d : V} {s t : ℝ} {p : V → ℝ}
    (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d) :
    pivot a b c d s t p c = p c + pivotMass a b s p * (1 - t) := by
  simp [pivot, pointWeight, hac.symm, hbc.symm, hcd]

private theorem pivot_eval₄ {a b c d : V} {s t : ℝ} {p : V → ℝ}
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    pivot a b c d s t p d = p d + pivotMass a b s p * t := by
  simp [pivot, pointWeight, had.symm, hbd.symm, hcd.symm]

private theorem pivot_zero {a b c d : V} {s t : ℝ} {p : V → ℝ} (hs : 0 < s) (hs' : s < 1)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    pivot a b c d s t p a = 0 ∨ pivot a b c d s t p b = 0 := by
  rw [pivot_eval₁ hab hac had, pivot_eval₂ hab hbc hbd]
  rcases le_total (p a / (1 - s)) (p b / s) with h | h
  · left
    rw [pivotMass, min_eq_left h, div_mul_cancel₀ _ (by linarith)]
    exact sub_self _
  · right
    rw [pivotMass, min_eq_right h, div_mul_cancel₀ _ hs.ne', sub_self]

private theorem pivot_nonneg {a b c d : V} {s t : ℝ} {p : V → ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hp : ∀ i, 0 ≤ p i) (i : V) :
    0 ≤ pivot a b c d s t p i := by
  have hs₀ : 0 < 1 - s := sub_pos.mpr hs'
  by_cases ha : i = a
  · subst i
    rw [pivot_eval₁ hab hac had, sub_nonneg, ← le_div_iff₀ hs₀]
    exact min_le_left _ _
  by_cases hb : i = b
  · subst i
    rw [pivot_eval₂ hab hbc hbd, sub_nonneg, ← le_div_iff₀ hs]
    exact min_le_right _ _
  have hm : 0 ≤ pivotMass a b s p := le_min (div_nonneg (hp a) hs₀.le) (div_nonneg (hp b) hs.le)
  have hw (v : V) : 0 ≤ pointWeight v i := by unfold pointWeight; split <;> norm_num
  simp only [pivot, pointWeight, ha, hb, if_false, mul_zero, add_zero, sub_zero]
  exact add_nonneg (hp i) (mul_nonneg hm (add_nonneg (mul_nonneg (by linarith) (hw c))
    (mul_nonneg ht.le (hw d))))

private theorem sum_pointWeight {a : V} {u : Finset V} (ha : a ∈ u) :
    ∑ i ∈ u, pointWeight a i = 1 := by simp [pointWeight, ha]

private theorem pivot_coordinates {a b c d : V} {s t : ℝ} {p : V → ℝ} {u : Finset V}
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (ha : a ∈ u) (hb : b ∈ u) (hc : c ∈ u) (hd : d ∈ u) (hp : CoordinatesIn u p) :
    CoordinatesIn u (pivot a b c d s t p) := by
  refine ⟨fun i _ => pivot_nonneg hs hs' ht ht' hab hac had hbc hbd (coord_nonneg hp) i,
    fun i hi => ?_, ?_⟩
  · have hne (x : V) (hx : x ∈ u) : i ≠ x := fun h => hi (h.symm ▸ hx)
    simp [pivot, pointWeight, hne a ha, hne b hb, hne c hc, hne d hd, hp.2.1 i hi]
  · simp only [pivot, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_pointWeight ha, sum_pointWeight hb, sum_pointWeight hc, sum_pointWeight hd, hp.2.2]
    ring

private theorem pivot_reverse {a b c d : V} {s t : ℝ} {p : V → ℝ} (ht : 0 < t) (ht' : t < 1)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hp : ∀ i, 0 ≤ p i) (hz : p c = 0 ∨ p d = 0) :
    pivot c d a b t s (pivot a b c d s t p) = p := by
  have ht₀ : 0 < 1 - t := sub_pos.mpr ht'
  have hm : pivotMass c d t (pivot a b c d s t p) = pivotMass a b s p := by
    unfold pivotMass
    rw [pivot_eval₃ hac hbc hcd, pivot_eval₄ had hbd hcd, add_div, add_div,
      mul_div_cancel_right₀ _ ht₀.ne', mul_div_cancel_right₀ _ ht.ne']
    rw [min_add_add_right]
    change pivotMass c d t p + pivotMass a b s p = pivotMass a b s p
    rw [pivotMass_eq_zero ht ht' hp hz, zero_add]
  funext i
  simp only [pivot, hm]
  ring

end Pivot

private def gridWithFlip (c : GridVertex) (a : Bool) : Set (Finset GridVertex) :=
  grid (fun u => if u = c then a else false)

private def gridCorners (c : GridVertex) : Finset GridVertex :=
  {c, northeast c, east c, north c}

private def gridPair (c : GridVertex) : Bool → GridVertex × GridVertex
  | false => (c, northeast c)
  | true => (east c, north c)

private theorem gridPair_properties (c : GridVertex) (a : Bool) :
    let p := gridPair c a
    let q := gridPair c (!a)
    p.1 ≠ p.2 ∧ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 ∧ q.1 ≠ q.2 ∧
    p.1 ∈ gridCorners c ∧ p.2 ∈ gridCorners c ∧ q.1 ∈ gridCorners c ∧ q.2 ∈ gridCorners c := by
  revert c a
  decide

private theorem gridPair_subset_iff (c v : GridVertex) (a b d : Bool) :
    ({(gridPair c a).1, (gridPair c a).2} : Finset GridVertex) ⊆ gridFace v b d ↔
      c = v ∧ a = b := by
  revert c v a b d
  decide

private theorem gridFace_opposite_eq_erase (c : GridVertex) (a b : Bool) :
    gridFace c (!a) b = (gridCorners c).erase (if b then (gridPair c a).1 else (gridPair c a).2) := by
  revert c a b
  decide

private theorem gridFace_subset_corners (c : GridVertex) (a b : Bool) :
    gridFace c a b ⊆ gridCorners c := by
  revert c a b
  decide

private theorem zero_of_pair_not_subset {V : Type*} [DecidableEq V] {t : Finset V} {p : V → ℝ}
    {a b : V} (hp : CoordinatesIn t p) (h : ¬ ({a,b} : Finset V) ⊆ t) :
    p a = 0 ∨ p b = 0 := by
  by_cases ha : a ∈ t
  · right
    refine hp.2.1 b (fun hb => h ?_)
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · exact Or.inl (hp.2.1 a ha)

private noncomputable def gridPivot (c : GridVertex) (a : Bool) (s t : ℝ) :
    (GridVertex → ℝ) → (GridVertex → ℝ) :=
  let p := gridPair c a
  let q := gridPair c (!a)
  pivot p.1 p.2 q.1 q.2 s t

private theorem gridPivot_coordinates (c : GridVertex) (a : Bool) (s t : ℝ)
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (p : Realization (gridWithFlip c a)) :
    ∃ f ∈ gridWithFlip c (!a), CoordinatesIn f (gridPivot c a s t p.val) := by
  rcases p.property with ⟨f, ⟨v, b, rfl⟩, hp⟩
  change CoordinatesIn (gridFace v (if v = c then a else false) b) p.val at hp
  by_cases hcv : v = c
  · subst v
    simp only [if_pos rfl] at hp
    obtain ⟨hab, hac, had, hbc, hbd, _, ha, hb, hc, hd⟩ := gridPair_properties c a
    have hquad := pivot_coordinates hs hs' ht ht' hab hac had hbc hbd ha hb hc hd
      (coord_mono hp (gridFace_subset_corners c a b))
    have hzero := pivot_zero (p := p.val) (t := t) hs hs' hab hac had hbc hbd
    obtain ⟨b', hb'⟩ : ∃ b' : Bool, gridPivot c a s t p.val
        (if b' then (gridPair c a).1 else (gridPair c a).2) = 0 := by
      rcases hzero with hz | hz
      · exact ⟨true, hz⟩
      · exact ⟨false, hz⟩
    refine ⟨gridFace c (!a) b', ⟨c, b', by simp⟩, ?_⟩
    rw [gridFace_opposite_eq_erase]
    refine coord_restrict hquad (Finset.erase_subset _ _) (fun i hi hni => ?_)
    have hi' : i = if b' then (gridPair c a).1 else (gridPair c a).2 := by
      simpa [Finset.mem_erase, hi] using hni
    simpa only [hi'] using hb'
  · simp only [if_neg hcv] at hp
    have hzero := zero_of_pair_not_subset hp (fun H => hcv ((gridPair_subset_iff c v a false b).mp H).1.symm)
    rw [show gridPivot c a s t p.val = p.val from
      pivot_eq_of_zero hs hs' (coord_nonneg hp) hzero]
    exact ⟨gridFace v false b, ⟨v, b, by simp [hcv]⟩, hp⟩

private theorem gridPivot_reverse (c : GridVertex) (a : Bool) (s t : ℝ)
    (ht : 0 < t) (ht' : t < 1) (p : Realization (gridWithFlip c a)) :
    gridPivot c (!a) t s (gridPivot c a s t p.val) = p.val := by
  rcases p.property with ⟨f, ⟨v, b, rfl⟩, hp⟩
  obtain ⟨_, hac, had, hbc, hbd, hcd, _⟩ := gridPair_properties c a
  have hnot : ¬ ({(gridPair c (!a)).1, (gridPair c (!a)).2} : Finset GridVertex) ⊆
      gridFace v (if v = c then a else false) b := by
    intro h
    obtain ⟨rfl, hh⟩ := (gridPair_subset_iff _ _ _ _ _).mp h
    cases a <;> simp at hh
  have h := pivot_reverse (s := s) ht ht' hac had hbc hbd hcd (coord_nonneg hp)
    (zero_of_pair_not_subset hp hnot)
  simpa only [gridPivot, Bool.not_not] using h

private noncomputable def gridFlipHomeomorph (c : GridVertex) (a : Bool) (s t : ℝ)
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1) :
    Realization (gridWithFlip c a) ≃ₜ Realization (gridWithFlip c (!a)) where
  toFun p := ⟨gridPivot c a s t p.val, gridPivot_coordinates c a s t hs hs' ht ht' p⟩
  invFun p := ⟨gridPivot c (!a) t s p.val, by
    simpa only [Bool.not_not] using gridPivot_coordinates c (!a) t s ht ht' hs hs' p⟩
  left_inv p := Subtype.ext (gridPivot_reverse c a s t ht ht' p)
  right_inv p := Subtype.ext (by simpa only [Bool.not_not] using gridPivot_reverse c (!a) t s hs hs' p)
  continuous_toFun := ((continuous_pivot _ _ _ _ _ _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_pivot _ _ _ _ _ _).comp continuous_subtype_val).subtype_mk _

end OMA.Mo412611

open Set Filter Function Complex
open scoped Topology ComplexConjugate

namespace OMA.Mo412611

private def LocallyHolomorphicOrAntiholomorphic (f : ℂ → ℂ) (z : ℂ) : Prop :=
  (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) ∨
    (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (conj ∘ f) w)

private theorem deriv_zero_of_differentiable_conj {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hc : DifferentiableAt ℂ (conj ∘ f) z) :
    deriv f z = 0 := by
  have hreal := (differentiableAt_complex_iff_differentiableAt_real.mp hf).2
  have hconj := (differentiableAt_complex_iff_differentiableAt_real.mp hc).2
  rw [show conj ∘ f = (conjCLE : ℂ →L[ℝ] ℂ) ∘ f from rfl,
    fderiv_comp _ (ContinuousLinearMap.differentiableAt _) (hf.restrictScalars ℝ),
    ContinuousLinearMap.fderiv] at hconj
  change conj (fderiv ℝ f z I) = I * conj (fderiv ℝ f z 1) at hconj
  rw [hreal, smul_eq_mul, map_mul, conj_I, neg_mul, neg_eq_iff_add_eq_zero, ← two_mul,
    mul_eq_zero] at hconj
  have hzero := hconj.resolve_left (by norm_num)
  rw [mul_eq_zero] at hzero
  have hvalue : fderiv ℝ f z 1 = 0 := by
    have := hzero.resolve_left I_ne_zero
    simpa using congrArg conj this
  simpa [hf.fderiv_restrictScalars (𝕜 := ℝ), fderiv_apply_one_eq_deriv] using hvalue

private theorem differentiable_or_conj_of_locally_conformal {f : ℂ → ℂ} {s : Set ℂ}
    (hf : Continuous f) (hs : IsClosed s) (hcount : s.Countable)
    (hinj : ∀ z ∉ s, ∃ u ∈ 𝓝 z, InjOn f u)
    (hloc : ∀ z ∉ s, LocallyHolomorphicOrAntiholomorphic f z) :
    Differentiable ℂ f ∨ Differentiable ℂ (conj ∘ f) := by
  let u := {z | ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w} \ s
  let v := {z | ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (conj ∘ f) w} \ s
  have hu : IsOpen u := isOpen_setOf_eventually_nhds.sdiff hs
  have hv : IsOpen v := isOpen_setOf_eventually_nhds.sdiff hs
  have hcover : sᶜ ⊆ u ∪ v := fun z hz => (hloc z hz).imp (fun h => ⟨h, hz⟩)
    (fun h => ⟨h, hz⟩)
  have hdisj : Disjoint u v := by
    rw [Set.disjoint_left]
    intro z hzu hzv
    obtain ⟨w, hw, hwinj⟩ := hinj z hzu.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (inter_mem hw ((hu.inter hv).mem_nhds ⟨hzu, hzv⟩))
    have hdiff : DifferentiableOn ℂ f (Metric.ball z r) := fun x hx =>
      ((hball hx).2.1.1.self_of_nhds).differentiableWithinAt
    have hzero : Set.EqOn (deriv f) 0 (Metric.ball z r) := fun x hx =>
      deriv_zero_of_differentiable_conj (hball hx).2.1.1.self_of_nhds
        (hball hx).2.2.1.self_of_nhds
    have hz : z ∈ Metric.ball z r := Metric.mem_ball_self hr
    have hz' : z + (↑(r / 2) : ℂ) ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    have heq := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball z r).isPreconnected hdiff hzero hz hz'
    have hzz := hwinj (hball hz).1 (hball hz').1 heq
    have hrr : (↑(r / 2) : ℂ) = 0 := by linear_combination -hzz
    exact (half_pos hr).ne' (ofReal_eq_zero.mp hrr)
  have hremove {g : ℂ → ℂ} (hg : Continuous g)
      (hd : ∀ z ∉ s, DifferentiableAt ℂ g z) : Differentiable ℂ g := by
    intro z
    exact (hasFPowerSeriesOnBall_of_differentiable_off_countable (R := 1) (c := z) hcount
      hg.continuousOn (fun w hw => hd w hw.2) (by norm_num)).analyticAt.differentiableAt
  have hconn := (hcount.isConnected_compl_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ)).2
  rcases hconn.subset_or_subset hu hv hdisj hcover with h | h
  · exact Or.inl (hremove hf (fun z hz => (h hz).1.self_of_nhds))
  · exact Or.inr (hremove (continuous_conj.comp hf) (fun z hz => (h hz).1.self_of_nhds))

private theorem affine_of_add_periods {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : Differentiable ℂ f) {a b : ℂ}
    (h₁ : ∀ z, f (z + (r : ℂ)) = f z + a)
    (h₂ : ∀ z, f (z + (r : ℂ) * I) = f z + b) :
    ∃ c, ∀ z, f z = c * z + f 0 := by
  have periodicDeriv (p k : ℂ) (h : ∀ z, f (z + p) = f z + k) :
      Periodic (deriv f) p := by
    intro z
    rw [← deriv_comp_add_const, funext h, deriv_add_const]
  have hp := periodicDeriv _ _ h₁
  have hq := periodicDeriv _ _ h₂
  let box := Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) r
  let rect := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) '' box
  have hcompact : IsCompact rect := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hbdd : Bornology.IsBounded (Set.range (deriv f)) := by
    refine (hcompact.image hf.deriv.continuous).isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    let i : ℤ := ⌊z.re / r⌋
    let j : ℤ := ⌊z.im / r⌋
    have bounds (x : ℝ) : x - (⌊x / r⌋ : ℤ) * r ∈ Set.Icc (0 : ℝ) r := by
      have hlow := Int.floor_le (x / r)
      have hhigh := Int.lt_floor_add_one (x / r)
      constructor
      · exact sub_nonneg.mpr ((le_div_iff₀ hr).mp hlow)
      · have := (div_lt_iff₀ hr).mp hhigh
        linarith
    let w := z - i • (r : ℂ) - j • ((r : ℂ) * I)
    refine ⟨w, ⟨(z.re - i * r, z.im - j * r), ⟨bounds _, bounds _⟩, ?_⟩, ?_⟩
    · apply Complex.ext <;> simp [w, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, zsmul_eq_mul] <;> ring
    · rw [show deriv f w = deriv f (z - i • (r : ℂ)) from hq.sub_zsmul_eq j,
        hp.sub_zsmul_eq]
  have hconstant : ∀ z, deriv f z = deriv f 0 := fun z =>
    hf.deriv.apply_eq_apply_of_bounded hbdd z 0
  refine ⟨deriv f 0, fun z => ?_⟩
  let g := fun w : ℂ => f w - deriv f 0 * w
  have hl : Differentiable ℂ (fun w : ℂ => deriv f 0 * w) := by fun_prop
  have hg : Differentiable ℂ g := hf.sub hl
  have hgz : ∀ w, deriv g w = 0 := by
    intro w
    have hlin : HasDerivAt (fun x : ℂ => deriv f 0 * x) (deriv f 0) w := by
      simpa using (hasDerivAt_id w).const_mul (deriv f 0)
    exact ((hf w).hasDerivAt.sub hlin).deriv.trans (sub_eq_zero.mpr (hconstant w))
  have heq := is_const_of_deriv_eq_zero hg hgz z 0
  have : f z - deriv f 0 * z = f 0 := by simpa [g] using heq
  linear_combination this

private abbrev GridTorus := AddCircle (3 : ℝ) × AddCircle (3 : ℝ)

private noncomputable def torusPlane (k h : ℝ) (p : ℝ × ℝ) : ℂ :=
  ⟨p.1 + k * p.2, h * p.2⟩

private noncomputable def torusCoords (k h : ℝ) (hh : h ≠ 0) : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (z.re - k * (z.im / h), z.im / h)
  invFun := torusPlane k h
  left_inv z := by
    apply Complex.ext
    · simp [torusPlane]
    · simp [torusPlane, hh, mul_div_cancel₀]
  right_inv p := by
    have hv : h * p.2 / h = p.2 := by field_simp
    simp [torusPlane, hv]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    change Continuous (Complex.equivRealProdCLM.symm ∘
      (fun p : ℝ × ℝ => (p.1 + k * p.2, h * p.2)))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)

private def torusQuotient (p : ℝ × ℝ) : GridTorus := (↑p.1, ↑p.2)

private noncomputable def torusWrap (k h : ℝ) (hh : h ≠ 0) :=
  torusQuotient ∘ torusCoords k h hh

private theorem localHomeomorph_torusWrap (k h : ℝ) (hh : h ≠ 0) :
    IsLocalHomeomorph (torusWrap k h hh) := by
  have hquot : IsLocalHomeomorph torusQuotient := by
    intro p
    obtain ⟨c, hc, hce⟩ := AddCircle.isLocalHomeomorph_coe (3 : ℝ) p.1
    obtain ⟨d, hd, hde⟩ := AddCircle.isLocalHomeomorph_coe (3 : ℝ) p.2
    refine ⟨c.prod d, ⟨hc, hd⟩, ?_⟩
    funext p
    exact Prod.ext (congrFun hce p.1) (congrFun hde p.2)
  exact hquot.comp (torusCoords k h hh).isLocalHomeomorph

private noncomputable def sourceWrap : ℂ → GridTorus := torusWrap 0 1 one_ne_zero

private noncomputable def rhombusHeight : ℝ := 3 * √7 / 8

private theorem rhombusHeight_ne : rhombusHeight ≠ 0 := by
  unfold rhombusHeight
  positivity

private noncomputable def targetWrap : ℂ → GridTorus :=
  torusWrap (1 / 8) rhombusHeight rhombusHeight_ne

private theorem sourceWrap_apply (z : ℂ) :
    sourceWrap z = (↑z.re, ↑z.im) := by
  simp [sourceWrap, torusWrap, torusCoords, torusQuotient]

private theorem sourceWrap_period :
    Periodic sourceWrap (3 : ℂ) ∧ Periodic sourceWrap (3 * I) := by
  have h : ((3 : ℝ) : AddCircle (3 : ℝ)) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨1, by simp⟩
  constructor <;> intro z <;> simp [sourceWrap_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, AddCircle.coe_add, h]

private theorem circle_lift (f : C(ℂ, AddCircle (3 : ℝ))) :
    ∃ g : C(ℂ, ℝ), ∀ z, (g z : AddCircle (3 : ℝ)) = f z := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨g, hg, _⟩ := (AddCircle.isCoveringMap_coe (3 : ℝ)).existsUnique_continuousMap_lifts
    f 0 a ha
  exact ⟨g, fun z => congrFun hg.2 z⟩

private theorem circle_lift_shift (g : C(ℂ, ℝ)) (p : ℂ)
    (hp : Periodic (fun z => (g z : AddCircle (3 : ℝ))) p) :
    ∃ n : ℤ, ∀ z, g (z + p) = g z + n • (3 : ℝ) := by
  let d := fun z : ℂ => g (z + p) - g z
  have hd : Continuous d := (g.continuous.comp (by fun_prop)).sub g.continuous
  have hd' : ∀ z, d z ∈ AddSubgroup.zmultiples (3 : ℝ) := by
    intro z
    apply (AddCircle.coe_eq_zero_iff _).mp
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (hp z)
  letI := NormedSpace.discreteTopology_zmultiples (3 : ℝ)
  have himage : (Set.range d).Subsingleton :=
    (isPreconnected_range hd).isDiscrete_iff_subsingleton.mp
      ((DiscreteTopology.isDiscrete (s := (AddSubgroup.zmultiples (3 : ℝ) : Set ℝ))).mono
        (Set.range_subset_iff.mpr hd'))
  obtain ⟨n, hn⟩ := hd' 0
  exact ⟨n, fun z => sub_eq_iff_eq_add'.mp ((himage (mem_range_self z) (mem_range_self 0)).trans hn.symm)⟩

private def IsRhombusPeriod (z : ℂ) : Prop :=
  ∃ m n : ℤ, z = torusPlane (1 / 8) rhombusHeight (m • (3 : ℝ), n • (3 : ℝ))

private theorem isRhombusPeriod_neg {z : ℂ} (hz : IsRhombusPeriod z) :
    IsRhombusPeriod (-z) := by
  obtain ⟨m, n, rfl⟩ := hz
  refine ⟨-m, -n, ?_⟩
  apply Complex.ext <;> simp [torusPlane] <;> ring

private theorem rhombus_periods_not_quarter_turn {a : ℂ}
    (ha : IsRhombusPeriod a) (hb : IsRhombusPeriod (a * I)) : a = 0 := by
  obtain ⟨m, n, rfl⟩ := ha
  obtain ⟨k, l, hk⟩ := hb
  have hi : Irrational (√7 : ℝ) := by norm_num
  have h₁ := congrArg Complex.re hk
  have h₂ := congrArg Complex.im hk
  simp [torusPlane, rhombusHeight, Complex.mul_re, Complex.mul_im, zsmul_eq_mul] at h₁ h₂
  have hz₁ : n = 0 := by
    by_contra hn
    apply hi.ne_rational (-(8 * k + l)) (3 * n)
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    apply (eq_div_iff (mul_ne_zero (by norm_num) hn')).mpr
    linear_combination -(8 / 3 : ℝ) * h₁
  have hz₂ : l = 0 := by
    by_contra hl
    apply hi.ne_rational (8 * m + n) (3 * l)
    push_cast
    have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
    apply (eq_div_iff (mul_ne_zero (by norm_num) hl')).mpr
    linear_combination -(8 / 3 : ℝ) * h₂
  subst n l
  have hm : (m : ℝ) = 0 := by simpa using h₂
  apply Complex.ext <;> simp [torusPlane, zsmul_eq_mul, hm]

private theorem torus_lift (H : GridTorus ≃ₜ GridTorus) :
    ∃ f : ℂ → ℂ, Continuous f ∧ targetWrap ∘ f = H ∘ sourceWrap ∧
      ∃ a b : ℂ, IsRhombusPeriod a ∧ IsRhombusPeriod b ∧
        (∀ z, f (z + 3) = f z + a) ∧ (∀ z, f (z + 3 * I) = f z + b) := by
  have hc : Continuous (H ∘ sourceWrap) :=
    H.continuous.comp (localHomeomorph_torusWrap 0 1 one_ne_zero).continuous
  obtain ⟨g₁, h₁⟩ := circle_lift ⟨fun z => (H (sourceWrap z)).1, hc.fst⟩
  obtain ⟨g₂, h₂⟩ := circle_lift ⟨fun z => (H (sourceWrap z)).2, hc.snd⟩
  change ∀ z, (g₁ z : AddCircle (3 : ℝ)) = (H (sourceWrap z)).1 at h₁
  change ∀ z, (g₂ z : AddCircle (3 : ℝ)) = (H (sourceWrap z)).2 at h₂
  let f := fun z => torusPlane (1 / 8) rhombusHeight (g₁ z, g₂ z)
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (torusCoords (1 / 8) rhombusHeight rhombusHeight_ne).continuous_invFun.comp
      (g₁.continuous.prodMk g₂.continuous)
  · funext z
    change torusQuotient (torusCoords (1 / 8) rhombusHeight rhombusHeight_ne
      ((torusCoords (1 / 8) rhombusHeight rhombusHeight_ne).symm (g₁ z, g₂ z))) = _
    rw [Homeomorph.apply_symm_apply]
    exact Prod.ext (h₁ z) (h₂ z)
  have shifts (p : ℂ) (hp : Periodic sourceWrap p) :
      ∃ a, IsRhombusPeriod a ∧ ∀ z, f (z + p) = f z + a := by
    obtain ⟨m, hm⟩ := circle_lift_shift g₁ p (fun z => by dsimp only; rw [h₁, h₁, hp])
    obtain ⟨n, hn⟩ := circle_lift_shift g₂ p (fun z => by dsimp only; rw [h₂, h₂, hp])
    refine ⟨_, ⟨m, n, rfl⟩, fun z => ?_⟩
    apply Complex.ext <;> simp [f, torusPlane, hm, hn, Complex.add_re, Complex.add_im] <;> ring
  obtain ⟨a, ha, hsa⟩ := shifts 3 sourceWrap_period.1
  obtain ⟨b, hb, hsb⟩ := shifts (3 * I) sourceWrap_period.2
  exact ⟨a, b, ha, hb, hsa, hsb⟩

private theorem no_locally_conformal_torus_lift {H : GridTorus ≃ₜ GridTorus}
    (hH : ∀ f : ℂ → ℂ, Continuous f → targetWrap ∘ f = H ∘ sourceWrap →
      ∃ s : Set ℂ, IsClosed s ∧ s.Countable ∧
        ∀ z ∉ s, LocallyHolomorphicOrAntiholomorphic f z) : False := by
  obtain ⟨f, hf, hwrap, a, b, ha, hb, h₁, h₂⟩ := torus_lift H
  obtain ⟨s, hs, hs', hf'⟩ := hH f hf hwrap
  have hinj : ∀ z, ∃ u ∈ 𝓝 z, Set.InjOn f u := by
    intro z
    obtain ⟨u, hu, hz, h'u⟩ := (localHomeomorph_torusWrap 0 1 one_ne_zero).isLocallyInjective z
    exact ⟨u, hu.mem_nhds hz, fun x hx y hy hxy => h'u hx hy (H.injective
      ((congrFun hwrap x).symm.trans ((congrArg targetWrap hxy).trans (congrFun hwrap y))))⟩
  have hr : (0 : ℝ) < 3 := by norm_num
  have impossible {g : ℂ → ℂ} {a' b' : ℂ} (gdiff : Differentiable ℂ g)
      (g₁ : ∀ z, g (z + 3) = g z + a') (g₂ : ∀ z, g (z + 3 * I) = g z + b') :
      ∃ c : ℂ, a' = c * 3 ∧ b' = c * (3 * I) ∧ ∀ z, g z = c * z + g 0 := by
    obtain ⟨c, hc⟩ := affine_of_add_periods hr gdiff g₁ g₂
    refine ⟨c, ?_, ?_, hc⟩
    · have h := g₁ 0
      simp only [zero_add, hc 3] at h
      linear_combination -h
    · have h := g₂ 0
      simp only [zero_add, hc (3 * I)] at h
      linear_combination -h
  have hconst : ∀ z, f z = f 0 := by
    rcases differentiable_or_conj_of_locally_conformal hf hs hs' (fun z _ => hinj z) hf' with hd | hd
    · obtain ⟨c, hc₁, hc₂, hc⟩ := impossible hd h₁ h₂
      have hab : a * I = b := by rw [hc₁, hc₂, mul_assoc]
      have haz := rhombus_periods_not_quarter_turn ha (hab.symm ▸ hb)
      have hcz : c = 0 := (mul_eq_zero.mp (hc₁.symm.trans haz)).resolve_right (by norm_num)
      intro z
      simpa [hcz] using hc z
    · have hh₁ : ∀ z, (conj ∘ f) (z + 3) = (conj ∘ f) z + conj a := fun z => by
        simp [h₁]
      have hh₂ : ∀ z, (conj ∘ f) (z + 3 * I) = (conj ∘ f) z + conj b := fun z => by
        simp [h₂]
      obtain ⟨c, hc₁, hc₂, hc⟩ := impossible hd hh₁ hh₂
      have hab : conj a * I = conj b := by rw [hc₁, hc₂, mul_assoc]
      have hab' : a * I = -b := by
        have hh := congrArg conj hab
        simp at hh
        linear_combination -hh
      have haz := rhombus_periods_not_quarter_turn ha (hab'.symm ▸ isRhombusPeriod_neg hb)
      have hcz : c = 0 := (mul_eq_zero.mp (hc₁.symm.trans (by simp [haz]))).resolve_right (by norm_num)
      intro z
      have hh := hc z
      simp [hcz] at hh
      exact (starRingEnd ℂ).injective hh
  obtain ⟨u, hu, hi⟩ := hinj 0
  obtain ⟨r, hr', hb'⟩ := Metric.mem_nhds_iff.mp hu
  have hz : (↑(r / 2) : ℂ) ∈ Metric.ball 0 r := by
    simp only [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr')]
    linarith
  have := hi (hb' hz) (hb' (Metric.mem_ball_self hr')) (hconst _)
  exact (half_pos hr').ne' (ofReal_eq_zero.mp this)

end OMA.Mo412611

namespace OMA.Mo412611

private noncomputable def barycenter {V : Type*} (t : Finset V) (P : V → ℂ) (p : V → ℝ) : ℂ :=
  ∑ i ∈ t, (p i : ℂ) * P i

private theorem double_sum_squared_sub {V : Type*} (t : Finset V) (d u : V → ℝ)
    (hd : ∑ i ∈ t, d i = 0) :
    (∑ i ∈ t, ∑ j ∈ t, d i * d j * (u i - u j) ^ 2) =
      -2 * (∑ i ∈ t, d i * u i) ^ 2 := by
  calc
    _ = ∑ i ∈ t, (d i * u i ^ 2 * (∑ j ∈ t, d j) -
        2 * d i * u i * (∑ j ∈ t, d j * u j) + d i * (∑ j ∈ t, d j * u j ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i ∈ t, ((-2 * (∑ j ∈ t, d j * u j)) * (d i * u i) +
        (∑ j ∈ t, d j * u j ^ 2) * d i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hd]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd]
      ring

private theorem squaredFaceDist_eq_dist_barycenter {V : Type*} [DecidableEq V] {T : Set (Finset V)}
    {l : Edge T → ℝ} {t : Finset V} {P : V → ℂ} {p q : V → ℝ}
    (hp : CoordinatesIn t p) (hq : CoordinatesIn t q)
    (hP : ∀ i ∈ t, ∀ j ∈ t, edgeLength l i j ^ 2 = dist (P i) (P j) ^ 2) :
    squaredFaceDist l t p q = dist (barycenter t P p) (barycenter t P q) ^ 2 := by
  let d : V → ℝ := fun i => p i - q i
  have hd : ∑ i ∈ t, d i = 0 := by
    simp [d, Finset.sum_sub_distrib, hp.2.2, hq.2.2]
  have han :
      (∑ i ∈ t, ∑ j ∈ t, d i * d j * edgeLength l i j ^ 2) =
      (∑ i ∈ t, ∑ j ∈ t, d i * d j * ((P i).re - (P j).re) ^ 2) +
        (∑ i ∈ t, ∑ j ∈ t, d i * d j * ((P i).im - (P j).im) ^ 2) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hP i hi j hj, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
    ring
  change -(_) / 2 = _
  rw [han, double_sum_squared_sub t d (fun i => (P i).re) hd,
    double_sum_squared_sub t d (fun i => (P i).im) hd, dist_eq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  simp only [barycenter, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
  simp [d, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem barycenter_mono {V : Type*} [DecidableEq V] {t u : Finset V}
    {P : V → ℂ} {p : V → ℝ} (hp : CoordinatesIn t p) (htu : t ⊆ u) :
    barycenter t P p = barycenter u P p := by
  apply Finset.sum_subset htu
  intro i hi hni
  simp [hp.2.1 i hni]

private theorem barycenter_pivot {V : Type*} [DecidableEq V] {a b c d : V}
    {s t : ℝ} {p : V → ℝ} {u : Finset V} {P : V → ℂ}
    (ha : a ∈ u) (hb : b ∈ u) (hc : c ∈ u) (hd : d ∈ u)
    (h : ((1 - s : ℝ) : ℂ) * P a + (s : ℂ) * P b =
      ((1 - t : ℝ) : ℂ) * P c + (t : ℂ) * P d) :
    barycenter u P (pivot a b c d s t p) = barycenter u P p := by
  let m : ℝ := pivotMass a b s p
  have hsingle (x : V) (hx : x ∈ u) :
      (∑ i ∈ u, (pointWeight x i : ℂ) * P i) = P x := by
    simp_rw [pointWeight, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
      ite_mul, one_mul, zero_mul]
    simp [hx]
  have hadd (x y : V) (r : ℝ) (hx : x ∈ u) (hy : y ∈ u) :
      (∑ i ∈ u, (↑m * (↑(1 - r) * ↑(pointWeight x i) +
        ↑r * ↑(pointWeight y i)) : ℂ) * P i) =
          (m : ℂ) * ((↑(1 - r) : ℂ) * P x + (r : ℂ) * P y) := by
    simp only [mul_add, add_mul, mul_assoc, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hsingle x hx, hsingle y hy]
  simp only [barycenter, pivot, ← show m = pivotMass a b s p from rfl,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, sub_mul, add_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h₁ := hadd a b s ha hb
  have h₂ := hadd c d t hc hd
  simp only [Complex.ofReal_sub, mul_add, add_mul, sub_mul, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] at h₁ h₂ ⊢
  rw [h₁, h₂]
  simp only [Complex.ofReal_sub, Complex.ofReal_one] at h ⊢
  linear_combination (m : ℂ) * (-h)

private def corner (c : GridVertex) (i : Fin 4) : GridVertex :=
  if i = 0 then c else if i = 1 then northeast c else if i = 2 then east c else north c

private theorem corner_injective (c : GridVertex) : Function.Injective (corner c) := by
  revert c
  decide

private theorem gridCorners_eq_image (c : GridVertex) :
    gridCorners c = Finset.univ.image (corner c) := by
  revert c
  decide

private noncomputable def quadPosition (scaled : Bool) (i : Fin 4) : ℂ :=
  if i = 0 then 0 else if i = 1 then (if scaled then 2 else 3 / 2)
  else ⟨if scaled then 5 / 4 else 3 / 4, if i = 2 then Real.sqrt 7 / 4 else -Real.sqrt 7 / 4⟩

private noncomputable def quadVertexPosition (c : GridVertex) (scaled : Bool) (v : GridVertex) : ℂ :=
  if v = c then quadPosition scaled 0 else
  if v = northeast c then quadPosition scaled 1 else
  if v = east c then quadPosition scaled 2 else quadPosition scaled 3

private theorem quadVertexPosition_corner (c : GridVertex) (scaled : Bool) (i : Fin 4) :
    quadVertexPosition c scaled (corner c i) = quadPosition scaled i := by
  have h₀ (j : Fin 4) : corner c j = c ↔ j = 0 := by
    change corner c j = corner c 0 ↔ j = 0
    exact (corner_injective c).eq_iff
  have h₁ (j : Fin 4) : corner c j = northeast c ↔ j = 1 := by
    change corner c j = corner c 1 ↔ j = 1
    exact (corner_injective c).eq_iff
  have h₂ (j : Fin 4) : corner c j = east c ↔ j = 2 := by
    change corner c j = corner c 2 ↔ j = 2
    exact (corner_injective c).eq_iff
  simp only [quadVertexPosition, h₀, h₁, h₂]
  fin_cases i <;> rfl

private theorem quadSquaredDist (scaled : Bool) (i j : Fin 4) (hij : i ≠ j) :
    dist (quadPosition scaled i) (quadPosition scaled j) ^ 2 =
      if ({i,j} : Finset (Fin 4)) = {0,1} then (if scaled then 4 else 9/4) else
      if ({i,j} : Finset (Fin 4)) = {2,3} then 7 / 4 else
      if scaled ∧ (0 : Fin 4) ∈ ({i,j} : Finset (Fin 4)) then 2 else 1 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  cases scaled <;> fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim | skip
  all_goals
    simp only [quadPosition, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
    repeat first
      | rw [if_pos (by decide)]
      | rw [if_neg (by decide)]
    norm_num [Complex.div_re, Complex.div_im] <;> nlinarith

private theorem scaledMainDiagonal (scaled : Bool) :
    let k : ℝ := if scaled then 5/8 else 1/2
    ((1 - k : ℝ) : ℂ) * quadPosition scaled 0 + (k : ℂ) * quadPosition scaled 1 =
      ((1 - 1/2 : ℝ) : ℂ) * quadPosition scaled 2 + ((1/2 : ℝ) : ℂ) * quadPosition scaled 3 := by
  cases scaled <;> apply Complex.ext <;> simp only [quadPosition]
  all_goals
    repeat first
      | rw [if_pos (by decide)]
      | rw [if_neg (by decide)]
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im] <;> ring

private theorem gridQuadVertexPosition_matched (c : GridVertex) (scaled a : Bool) :
    let s : ℝ := if a then 1/2 else if scaled then 5/8 else 1/2
    let t : ℝ := if a then (if scaled then 5/8 else 1/2) else 1/2
    let P := quadVertexPosition c scaled
    ((1 - s : ℝ) : ℂ) * P (gridPair c a).1 + (s : ℂ) * P (gridPair c a).2 =
      ((1 - t : ℝ) : ℂ) * P (gridPair c (!a)).1 + (t : ℂ) * P (gridPair c (!a)).2 := by
  have h₀ : quadVertexPosition c scaled c = quadPosition scaled 0 :=
    quadVertexPosition_corner c scaled 0
  have h₁ : quadVertexPosition c scaled (northeast c) = quadPosition scaled 1 :=
    quadVertexPosition_corner c scaled 1
  have h₂ : quadVertexPosition c scaled (east c) = quadPosition scaled 2 :=
    quadVertexPosition_corner c scaled 2
  have h₃ : quadVertexPosition c scaled (north c) = quadPosition scaled 3 :=
    quadVertexPosition_corner c scaled 3
  cases a
  · simpa only [gridPair, Bool.not_false, ↓reduceIte, Bool.false_eq_true, h₀, h₁, h₂, h₃]
      using scaledMainDiagonal scaled
  · simpa only [gridPair, Bool.not_true, ↓reduceIte, h₀, h₁, h₂, h₃]
      using (scaledMainDiagonal scaled).symm

private theorem edgeLength_self_eq_zero {V : Type*} [DecidableEq V] {T : Set (Finset V)}
    (l : Edge T → ℝ) (i : V) : edgeLength l i i = 0 := by
  classical
  simp [edgeLength]

private theorem quad_edge_class (c : GridVertex) (i j : Fin 4) :
    (({corner c i,corner c j} : Finset GridVertex) = diagonal c ↔ ({i,j} : Finset (Fin 4)) = {0,1}) ∧
    (({corner c i,corner c j} : Finset GridVertex) = flippedDiagonal c ↔ ({i,j} : Finset (Fin 4)) = {2,3}) ∧
    (c ∈ ({corner c i,corner c j} : Finset GridVertex) ↔ (0 : Fin 4) ∈ ({i,j} : Finset (Fin 4))) := by
  revert c i j
  decide

private noncomputable def phaseLength (scaled a : Bool) (S : Finset GridVertex) (c : GridVertex) :
    Edge (gridWithFlip c a) → ℝ :=
  let l : Edge (gridWithFlip c a) → ℝ := fun e =>
    if a then afterFlipLength S c e.val else gridLength (if scaled then S else insert c S) e.val
  if scaled then rescale l c (Real.sqrt 2) else l

private theorem phaseLength_quad (scaled a b : Bool) (S : Finset GridVertex) (c : GridVertex)
    (hS : c ∉ S) (i j : GridVertex) (hi : i ∈ gridFace c a b) (hj : j ∈ gridFace c a b) :
    edgeLength (phaseLength scaled a S c) i j ^ 2 =
      dist (quadVertexPosition c scaled i) (quadVertexPosition c scaled j) ^ 2 := by
  by_cases hij : i = j
  · subst j
    simp [edgeLength_self_eq_zero]
  have hface : gridFace c a b ∈ gridWithFlip c a := ⟨c, b, by simp⟩
  have hsub : ({i,j} : Finset GridVertex) ⊆ gridFace c a b := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hne (v : GridVertex) (he : diagonal v = ({i,j} : Finset GridVertex)) :
      v = c ∧ a = false := diagonal_subset_gridFace.mp (he ▸ hsub)
  have hne' (he : flippedDiagonal c = ({i,j} : Finset GridVertex)) :
      a = true := (flippedDiagonal_subset_gridFace.mp (he ▸ hsub)).2
  have hi' := gridFace_subset_corners c a b hi
  have hj' := gridFace_subset_corners c a b hj
  rw [gridCorners_eq_image] at hi' hj'
  obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hi'
  obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hj'
  obtain ⟨hd, hfd, hv⟩ := quad_edge_class c i' j'
  rw [quadVertexPosition_corner, quadVertexPosition_corner,
    quadSquaredDist scaled _ _ (fun h => hij (congrArg _ h))]
  simp only [← hd, ← hfd, ← hv, length_faceEdge _ hface hi hj hij]
  let e : Finset GridVertex := {corner c i', corner c j'}
  change phaseLength scaled a S c (faceEdge hface hi hj hij) ^ 2 =
    if e = diagonal c then (if scaled then 4 else 9/4) else
    if e = flippedDiagonal c then 7 / 4 else if scaled ∧ c ∈ e then 2 else 1
  have hs₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs₇ := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  by_cases hdg : e = diagonal c
  · have ha := (hne c hdg.symm).2
    subst a
    have hc : c ∈ diagonal c := by simp [diagonal]
    cases scaled <;> simp [phaseLength, rescale, faceEdge, show corner c i' = corner c i' from rfl,
      show ({corner c i', corner c j'} : Finset GridVertex) = e from rfl, hdg, hc,
      gridLength_eq_diagonal, hS] <;> nlinarith [sq_nonneg (Real.sqrt 2)]
  by_cases hfdg : e = flippedDiagonal c
  · have ha := hne' hfdg.symm
    subst a
    have hc : c ∉ flippedDiagonal c := by
      have hh : ∀ v, v ∉ flippedDiagonal v := by decide
      exact hh c
    cases scaled <;> simp [phaseLength, rescale, faceEdge, afterFlipLength,
      show ({corner c i', corner c j'} : Finset GridVertex) = e from rfl, hdg, hfdg, hc, flippedDiagonal_ne_diagonal] <;> nlinarith
  have hl (A : Finset GridVertex) : gridLength A e = 1 := by
    have hn : ¬ ∃ v, diagonal v = e := fun ⟨v, hv⟩ => hdg (hv.symm.trans (congrArg diagonal (hne v hv).1))
    have hn' : ¬ ∃ v ∈ A, diagonal v = e := fun ⟨v, _, hv⟩ => hn ⟨v, hv⟩
    simp [gridLength, hn, hn']
  cases scaled <;> cases a <;> by_cases hc : c ∈ e <;>
    simp [phaseLength, rescale, faceEdge, afterFlipLength,
      show ({corner c i', corner c j'} : Finset GridVertex) = e from rfl, hdg, hfdg, hl, hc, hs₂]

private theorem flip_face_unchanged (c v : GridVertex) (a b : Bool) (hv : v ≠ c) :
    gridFace v false b ∈ gridWithFlip c a := ⟨v, b, by simp [hv]⟩

private theorem gridPivot_eq_of_other_face (c v : GridVertex) (a b : Bool) (hv : v ≠ c)
    {s t : ℝ} (hs : 0 < s) (hs' : s < 1) {p : GridVertex → ℝ}
    (hp : CoordinatesIn (gridFace v false b) p) : gridPivot c a s t p = p :=
  pivot_eq_of_zero hs hs' (coord_nonneg hp)
    (zero_of_pair_not_subset hp (fun H => hv ((gridPair_subset_iff c v a false b).mp H).1.symm))

private theorem flip_edgeLength_other (scaled a b : Bool) (S : Finset GridVertex)
    (c v : GridVertex) (hv : v ≠ c) (i j : GridVertex)
    (hi : i ∈ gridFace v false b) (hj : j ∈ gridFace v false b) :
    edgeLength (phaseLength scaled a S c) i j = edgeLength (phaseLength scaled (!a) S c) i j := by
  by_cases h : i = j
  · subst j
    simp [edgeLength_self_eq_zero]
  let e : Finset GridVertex := {i,j}
  have he : e ⊆ gridFace v false b := by
    intro k hk
    change k ∈ ({i,j} : Finset GridVertex) at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hb : e ≠ diagonal c := fun H => hv ((diagonal_subset_gridFace.mp (H ▸ he)).1.symm)
  have hf : e ≠ flippedDiagonal c := fun H =>
    Bool.noConfusion (flippedDiagonal_subset_gridFace.mp (H ▸ he)).2
  have hS := gridLength_insert_of_ne S c hb
  rw [length_faceEdge _ (flip_face_unchanged c v a b hv) hi hj h,
    length_faceEdge _ (flip_face_unchanged c v (!a) b hv) hi hj h]
  cases scaled <;> cases a <;> by_cases hcv : c ∈ e <;>
    simp [phaseLength, rescale, faceEdge, afterFlipLength,
      show ({i,j} : Finset GridVertex) = e from rfl, hf, hS, hcv]

private theorem flip_squaredFaceDist_other (scaled a b : Bool) (S : Finset GridVertex)
    (c v : GridVertex) (hv : v ≠ c) (p q : GridVertex → ℝ) :
    squaredFaceDist (phaseLength scaled a S c) (gridFace v false b) p q =
      squaredFaceDist (phaseLength scaled (!a) S c) (gridFace v false b) p q := by
  unfold squaredFaceDist
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [flip_edgeLength_other scaled a b S c v hv i j hi hj]

private noncomputable def flipParameter (scaled a : Bool) : ℝ :=
  if a then 1/2 else if scaled then 5/8 else 1/2

private theorem flipParameter_pos (scaled a : Bool) : 0 < flipParameter scaled a := by
  cases a <;> cases scaled <;> norm_num [flipParameter]

private theorem flipParameter_lt_one (scaled a : Bool) : flipParameter scaled a < 1 := by
  cases a <;> cases scaled <;> norm_num [flipParameter]

private noncomputable def phaseFlip (c : GridVertex) (scaled a : Bool) :=
  gridFlipHomeomorph c a (flipParameter scaled a) (flipParameter scaled (!a))
    (flipParameter_pos scaled a) (flipParameter_lt_one scaled a)
    (flipParameter_pos scaled (!a)) (flipParameter_lt_one scaled (!a))

private theorem phaseFlip_val_of_other (c v : GridVertex) (scaled a b : Bool) (hv : v ≠ c)
    (p : Realization (gridWithFlip c a)) (hp : CoordinatesIn (gridFace v false b) p.val) :
    (phaseFlip c scaled a p).val = p.val :=
  gridPivot_eq_of_other_face c v a b hv (flipParameter_pos scaled a) (flipParameter_lt_one scaled a) hp

private theorem phaseFlip_symm_val_of_other (c v : GridVertex) (scaled a b : Bool) (hv : v ≠ c)
    (p : Realization (gridWithFlip c a))
    (hp : CoordinatesIn (gridFace v false b) (phaseFlip c scaled a p).val) :
    p.val = (phaseFlip c scaled a p).val := by
  have h := gridPivot_eq_of_other_face c v (!a) b hv (t := flipParameter scaled a)
    (flipParameter_pos scaled (!a)) (flipParameter_lt_one scaled (!a)) hp
  exact (gridPivot_reverse c a _ _ (flipParameter_pos scaled (!a))
    (flipParameter_lt_one scaled (!a)) p).symm.trans h

private theorem phaseFlip_barycenter (c : GridVertex) (scaled a : Bool)
    (p : Realization (gridWithFlip c a)) :
    barycenter (gridCorners c) (quadVertexPosition c scaled) (phaseFlip c scaled a p).val =
      barycenter (gridCorners c) (quadVertexPosition c scaled) p.val := by
  obtain ⟨_, _, _, _, _, _, h₁, h₂, h₃, h₄⟩ := gridPair_properties c a
  apply barycenter_pivot h₁ h₂ h₃ h₄
  cases a <;> exact gridQuadVertexPosition_matched c scaled _

private theorem phaseFlip_squaredFaceDist_quad (c : GridVertex) (scaled a b d : Bool)
    (S : Finset GridVertex) (hS : c ∉ S) (p q : Realization (gridWithFlip c a))
    (hp : CoordinatesIn (gridFace c a b) p.val) (hq : CoordinatesIn (gridFace c a b) q.val)
    (hp' : CoordinatesIn (gridFace c (!a) d) (phaseFlip c scaled a p).val)
    (hq' : CoordinatesIn (gridFace c (!a) d) (phaseFlip c scaled a q).val) :
    squaredFaceDist (phaseLength scaled a S c) (gridFace c a b) p.val q.val =
      squaredFaceDist (phaseLength scaled (!a) S c) (gridFace c (!a) d)
        (phaseFlip c scaled a p).val (phaseFlip c scaled a q).val := by
  rw [squaredFaceDist_eq_dist_barycenter hp hq (fun i hi j hj => phaseLength_quad scaled a b S c hS i j hi hj),
    squaredFaceDist_eq_dist_barycenter hp' hq' (fun i hi j hj => phaseLength_quad scaled (!a) d S c hS i j hi hj)]
  rw [barycenter_mono hp (gridFace_subset_corners c a b),
    barycenter_mono hq (gridFace_subset_corners c a b),
    barycenter_mono hp' (gridFace_subset_corners c (!a) d),
    barycenter_mono hq' (gridFace_subset_corners c (!a) d),
    phaseFlip_barycenter, phaseFlip_barycenter]

private theorem centered_dist_of_cover {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {u : Set X} {p : ι → Set X} (hu : IsOpen u) (hp : ∀ i, IsClosed (p i))
    (hcover : u ⊆ ⋃ i, p i) {f g : X → ℂ}
    (hd : ∀ i, ∀ x ∈ u ∩ p i, ∀ y ∈ u ∩ p i, dist (f x) (f y) = dist (g x) (g y))
    {x : X} (hx : x ∈ u) :
    ∀ᶠ y in 𝓝 x, dist (f x) (f y) = dist (g x) (g y) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ p i → x ∈ p i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : x ∈ p i
    · exact Eventually.of_forall (fun _ _ => h)
    · have hm : ∀ᶠ y in 𝓝 x, y ∉ p i := (hp i).isOpen_compl.mem_nhds h
      exact hm.mono (fun _ hy hi => (hy hi).elim)
  filter_upwards [he, hu.mem_nhds hx] with y hy hyu
  obtain ⟨i, hiy⟩ := mem_iUnion.mp (hcover hyu)
  exact hd i x ⟨hx, hy i hiy⟩ y ⟨hyu, hiy⟩

private theorem dist_le_of_centered_dist_le {f : ℂ → ℂ} {u : Set ℂ}
    (hcv : Convex ℝ u) (hf : ContinuousOn f u)
    (h : ∀ z ∈ u, ∀ᶠ w in 𝓝 z, dist (f z) (f w) ≤ dist z w)
    {x y : ℂ} (hx : x ∈ u) (hy : y ∈ u) :
    dist (f x) (f y) ≤ dist x y := by
  let l := AffineMap.lineMap x y (k := ℝ)
  have hl : Continuous l := by
    change Continuous (fun t : ℝ => AffineMap.lineMap x y t)
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have hlu : MapsTo l (Icc 0 1) u := by
    intro t ht
    exact hcv.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  let g := fun t => dist (f x) (f (l t))
  have hg : ContinuousOn g (Icc 0 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn (hf.comp hl.continuousOn hlu)
  have hlim (t : ℝ) (ht : t ∈ Ico 0 1) (r : ℝ) (hr : dist x y < r) :
      ∃ᶠ v in 𝓝[>] t, slope g t v < r := by
    have hev := hl.continuousAt.eventually (h (l t) (hlu (Ico_subset_Icc_self ht)))
    apply Eventually.frequently
    have he := hev.filter_mono (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [he, self_mem_nhdsWithin] with v hv (htv : t < v)
    have htv' : 0 < v - t := sub_pos.mpr htv
    rw [slope_def_field]
    apply (div_lt_iff₀ htv').mpr
    have htri : g v - g t ≤ dist (f (l t)) (f (l v)) := by
      have := dist_triangle (f x) (f (l t)) (f (l v))
      dsimp only [g]
      linarith
    have hline : dist (l t) (l v) = (v - t) * dist x y := by
      rw [dist_lineMap_lineMap, Real.dist_eq, abs_sub_comm, abs_of_pos htv']
    exact htri.trans_lt (hv.trans_lt (by rw [hline, mul_comm r]; exact mul_lt_mul_of_pos_left hr htv'))
  have h' : g 1 ≤ dist x y * 1 := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary
      (B := fun t => dist x y * t) (B' := fun _ => dist x y)
      hg ?_ (by fun_prop) (fun t _ => ?_) hlim (by norm_num)
    · simp [g, l]
    · exact ((hasDerivAt_id t).const_mul (dist x y)).hasDerivWithinAt.congr_deriv (mul_one _)
  simpa [g, l] using h'

private theorem dist_preserving_on_ball_of_centered {e : OpenPartialHomeomorph ℂ ℂ}
    (he : ∀ z ∈ e.source, ∀ᶠ w in 𝓝 z, dist (e z) (e w) = dist z w)
    {z : ℂ} (hz : z ∈ e.source) :
    ∃ r > 0, ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r,
      dist (e x) (e y) = dist x y := by
  have hs : ∀ v ∈ e.target, ∀ᶠ w in 𝓝 v, dist (e.symm v) (e.symm w) = dist v w := by
    intro v hv
    have he' := he (e.symm v) (e.map_target hv)
    have hc := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hv)).eventually he'
    filter_upwards [hc, e.open_target.mem_nhds hv] with w hw hwt
    simpa only [e.right_inv hv, e.right_inv hwt] using hw.symm
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hz))
  have hcont := e.continuousOn.continuousAt (e.open_source.mem_nhds hz)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hz) (hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ hR)))
  refine ⟨r, hr, fun x hx y hy => le_antisymm ?_ ?_⟩
  · exact dist_le_of_centered_dist_le (convex_ball _ _) (e.continuousOn.mono (fun w hw => (hrs hw).1))
      (fun w hw => (he w (hrs hw).1).mono fun _ h => h.le) hx hy
  · have hh := dist_le_of_centered_dist_le (convex_ball _ _) (e.symm.continuousOn.mono hRs)
      (fun w hw => (hs w (hRs hw)).mono fun _ h => h.le) (hrs hx).2 (hrs hy).2
    simpa only [e.left_inv (hrs hx).1, e.left_inv (hrs hy).1] using hh

private theorem complex_dot_eq_of_normSq {a b u v : ℂ}
    (ha : normSq a = normSq u) (hb : normSq b = normSq v)
    (hab : normSq (a - b) = normSq (u - v)) :
    a.re * b.re + a.im * b.im = u.re * v.re + u.im * v.im := by
  simp only [normSq_apply, sub_re, sub_im] at ha hb hab
  linear_combination (ha + hb - hab) / 2

private theorem locallyConformal_of_dist_preserving {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r, dist (f x) (f y) = dist x y) :
    LocallyHolomorphicOrAntiholomorphic f z := by
  let t : ℝ := r / 2
  have ht : 0 < t := half_pos hr
  have ht' : t < r := half_lt_self hr
  let x := z + (t : ℂ)
  let y := z + (t : ℂ) * I
  have hz : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hx : x ∈ Metric.ball z r := by
    simpa [x, Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_of_pos ht] using ht'
  have hy : y ∈ Metric.ball z r := by
    simpa [y, Metric.mem_ball, dist_eq_norm, norm_mul, Real.norm_eq_abs, abs_of_pos ht] using ht'
  have hxz : ‖f x - f z‖ = t := by
    simpa [x, dist_eq_norm, Real.norm_eq_abs, abs_of_pos ht] using hf x hx z hz
  let a := (f x - f z) / (t : ℂ)
  have ha : ‖a‖ = 1 := by
    simp [a, norm_div, hxz, Real.norm_eq_abs, abs_of_pos ht, ht.ne']
  have hane : a ≠ 0 := by intro q; simp [q] at ha
  let g := fun w => (f w - f z) / a
  have hgx : g x = (t : ℂ) := by
    have htn : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    apply (div_eq_iff hane).mpr
    simp [g, a, mul_div_assoc, mul_comm (t : ℂ), div_mul_cancel₀, htn]
  have nd (v) (hv : v ∈ Metric.ball z r) (w) (hw : w ∈ Metric.ball z r) :
      normSq (g v - g w) = normSq ((v - z) - (w - z)) := by
    simp only [← Complex.sq_norm, g, ← sub_div, sub_sub_sub_cancel_right, norm_div, ha, div_one]
    rw [← dist_eq_norm, ← dist_eq_norm, hf v hv w hw]
  have np (w) (hw : w ∈ Metric.ball z r) : normSq (g w) = normSq (w - z) := by
    simpa [g] using nd w hw z hz
  have exact_re (w) (hw : w ∈ Metric.ball z r) : (g w).re = (w - z).re := by
    have h := complex_dot_eq_of_normSq (np w hw) (np x hx) (nd w hw x hx)
    simp [hgx, x] at h
    exact h.resolve_right ht.ne'
  have hyre : (g y).re = 0 := by simp [exact_re y hy, y, Complex.mul_re]
  have hisq : (g y).im ^ 2 = t ^ 2 := by
    have h := np y hy
    simp [hyre, y, normSq_apply, Complex.mul_re, Complex.mul_im] at h
    nlinarith
  have hi : (g y).im = t ∨ (g y).im = -t := by
    have he : ((g y).im - t) * ((g y).im + t) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with he | he
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have exact_im (w) (hw : w ∈ Metric.ball z r) :
      (g w).im * (g y).im = (w - z).im * t := by
    have hh := complex_dot_eq_of_normSq (np w hw) (np y hy) (nd w hw y hy)
    simpa [hyre, y, Complex.mul_re, Complex.mul_im] using hh
  have recover (w : ℂ) : f w = a * g w + f z := by
    rw [show a * g w = f w - f z by
      simpa only [g, mul_comm a] using div_mul_cancel₀ (f w - f z) hane]
    ring
  have heb : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball z r := Metric.ball_mem_nhds _ hr
  rcases hi with hi | hi
  · left
    have hEq : ∀ w ∈ Metric.ball z r, f w = a * (w - z) + f z := by
      intro w hw
      have hg : g w = w - z := Complex.ext (exact_re w hw)
        (mul_right_cancel₀ ht.ne' (hi ▸ exact_im w hw))
      rw [recover w, hg]
    filter_upwards [heb] with w hw
    have hnear : ∀ᶠ v in 𝓝 w, v ∈ Metric.ball z r := Metric.isOpen_ball.mem_nhds hw
    exact (show DifferentiableAt ℂ (fun q : ℂ => a * (q - z) + f z) w by fun_prop)
      |>.congr_of_eventuallyEq (hnear.mono (fun v hv => hEq v hv))
  · right
    have hEq : ∀ w ∈ Metric.ball z r, (conj ∘ f) w = conj a * (w - z) + conj (f z) := by
      intro w hw
      have him := exact_im w hw
      rw [hi, mul_neg, ← neg_mul] at him
      have hg : g w = conj (w - z) := Complex.ext (by simpa using exact_re w hw)
        (by
          have hh := mul_right_cancel₀ ht.ne' him
          simp only [conj_im, sub_im] at *
          linarith)
      simp [recover w, hg]
    filter_upwards [heb] with w hw
    have hnear : ∀ᶠ v in 𝓝 w, v ∈ Metric.ball z r := Metric.isOpen_ball.mem_nhds hw
    exact (show DifferentiableAt ℂ (fun q : ℂ => conj a * (q - z) + conj (f z)) w by fun_prop)
      |>.congr_of_eventuallyEq (hnear.mono (fun v hv => hEq v hv))

private theorem locallyConformal_of_centered_dist {e : OpenPartialHomeomorph ℂ ℂ}
    (he : ∀ z ∈ e.source, ∀ᶠ w in 𝓝 z, dist (e z) (e w) = dist z w)
    {z : ℂ} (hz : z ∈ e.source) : LocallyHolomorphicOrAntiholomorphic e z := by
  obtain ⟨r, hr, hdist⟩ := dist_preserving_on_ball_of_centered he hz
  exact locallyConformal_of_dist_preserving hr hdist

private theorem locallyConformal_openPartialHomeomorph_trans {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Finite ι]
    (c : OpenPartialHomeomorph X ℂ) (d : OpenPartialHomeomorph Y ℂ) (f : X ≃ₜ Y)
    (p : ι → Set X) (hp : ∀ i, IsClosed (p i)) (hcover : ∀ x : X, ∃ i, x ∈ p i)
    (hdist : ∀ i, ∀ x ∈ c.source ∩ f ⁻¹' d.source ∩ p i,
      ∀ y ∈ c.source ∩ f ⁻¹' d.source ∩ p i,
      dist (d (f x)) (d (f y)) = dist (c x) (c y))
    {x : X} (hcx : x ∈ c.source) (hdx : f x ∈ d.source) :
    LocallyHolomorphicOrAntiholomorphic (d ∘ f ∘ c.symm) (c x) := by
  let e := (c.symm.trans f.toOpenPartialHomeomorph).trans d
  let u := c.source ∩ f ⁻¹' d.source
  have hu : IsOpen u := c.open_source.inter (d.open_source.preimage f.continuous)
  have heq : ∀ z, z ∈ e.source ↔ z ∈ c.target ∧ c.symm z ∈ u := by
    intro z
    simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_apply,
      Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
      preimage_univ, inter_univ, mem_inter_iff, mem_preimage, u,
      OpenPartialHomeomorph.symm_source]
    exact ⟨fun ⟨hz, hd⟩ => ⟨hz, c.map_target hz, hd⟩, fun ⟨hz, _, hd⟩ => ⟨hz, hd⟩⟩
  have he : ∀ z ∈ e.source, ∀ᶠ w in 𝓝 z, dist (e z) (e w) = dist z w := by
    intro z hz
    obtain ⟨hzt, hzu⟩ := (heq z).mp hz
    have hc := c.symm.continuousOn.continuousAt (c.open_target.mem_nhds hzt)
    have hh := centered_dist_of_cover hu hp (fun w _ => mem_iUnion.mpr (hcover w)) hdist hzu
    filter_upwards [hc.eventually hh, c.open_target.mem_nhds hzt] with w hw hwt
    simpa only [e, OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      c.right_inv hzt, c.right_inv hwt] using hw
  exact locallyConformal_of_centered_dist he ((heq _).mpr
    ⟨c.map_source hcx, by rw [c.left_inv hcx]; exact ⟨hcx, hdx⟩⟩)


private theorem differentiableAt_conj_conj {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (conj z)) :
    DifferentiableAt ℂ (conj ∘ f ∘ conj) z := by
  have hr := hf.restrictScalars ℝ
  let C : ℂ →L[ℝ] ℂ := conjCLE
  have hc : Differentiable ℝ C := C.differentiable
  have hrC : DifferentiableAt ℝ f (C z) := hr
  have hfc : DifferentiableAt ℝ (f ∘ C) z := hrC.comp z (hc z)
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨(hc _).comp z hfc, ?_⟩
  have hcr := (differentiableAt_complex_iff_differentiableAt_real.mp hf).2
  change (fderiv ℝ (C ∘ (f ∘ C)) z) I = I • (fderiv ℝ (C ∘ (f ∘ C)) z) 1
  rw [fderiv_comp z (g := C) (hc _) hfc, fderiv_comp z (g := f) (f := C) hrC (hc z),
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  change conj (fderiv ℝ f (conj z) (conj I)) = I • conj (fderiv ℝ f (conj z) (conj 1))
  simp [hcr, smul_eq_mul]

private theorem locallyConformal_comp {f g : ℂ → ℂ} {z : ℂ} (hf₀ : ContinuousAt f z)
    (hf : LocallyHolomorphicOrAntiholomorphic f z)
    (hg : LocallyHolomorphicOrAntiholomorphic g (f z)) :
    LocallyHolomorphicOrAntiholomorphic (g ∘ f) z := by
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · left
    filter_upwards [hf, hf₀.eventually hg] with w hfw hgw
    exact hgw.comp w hfw
  · right
    filter_upwards [hf, hf₀.eventually hg] with w hfw hgw
    exact hgw.comp w hfw
  · right
    filter_upwards [hf, hf₀.eventually hg] with w hfw hgw
    have hh : DifferentiableAt ℂ (conj ∘ g ∘ conj) (conj (f w)) :=
      differentiableAt_conj_conj (by simpa using hgw)
    have hh' := hh.comp w hfw
    simpa only [Function.comp_def, conj_conj] using hh'
  · left
    filter_upwards [hf, hf₀.eventually hg] with w hfw hgw
    have hh : DifferentiableAt ℂ (conj ∘ (conj ∘ g) ∘ conj) (conj (f w)) :=
      differentiableAt_conj_conj (by simpa using hgw)
    have hh' := hh.comp w hfw
    simpa only [Function.comp_def, conj_conj] using hh'

private theorem isClosed_coordinates {V X : Type*} [DecidableEq V] [TopologicalSpace X]
    {p : X → V → ℝ} (hp : Continuous p) (t : Finset V) :
    IsClosed {x | CoordinatesIn t (p x)} := by
  have h (v : V) : Continuous (fun x => p x v) := (continuous_apply v).comp hp
  have h₁ : IsClosed (⋂ i, ⋂ _ : i ∈ t, {x | 0 ≤ p x i}) :=
    isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (h i)
  have h₂ : IsClosed (⋂ i, ⋂ _ : i ∉ t, {x | p x i = 0}) :=
    isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (h i) continuous_const
  have h₃ : IsClosed {x | (∑ i ∈ t, p x i) = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => h i) continuous_const
  convert h₁.inter (h₂.inter h₃) using 1
  ext x
  simp [CoordinatesIn]

private theorem gridFlip_compatible (c : GridVertex) (scaled a : Bool) (S : Finset GridVertex)
    (hS : c ∉ S) (u : OpenPartialHomeomorph (Realization (gridWithFlip c a)) ℂ)
    (v : OpenPartialHomeomorph (Realization (gridWithFlip c (!a))) ℂ)
    (hu : IsFlatChart (phaseLength scaled a S c) u)
    (hv : IsFlatChart (phaseLength scaled (!a) S c) v)
    {x : Realization (gridWithFlip c a)} (hx : x ∈ u.source)
    (hx' : phaseFlip c scaled a x ∈ v.source) :
    LocallyHolomorphicOrAntiholomorphic (v ∘ phaseFlip c scaled a ∘ u.symm) (u x) := by
  let f := phaseFlip c scaled a
  let T (i : GridVertex × Bool) := gridFace i.1 (if i.1 = c then a else false) i.2
  let U (i : GridVertex × Bool) := gridFace i.1 (if i.1 = c then !a else false) i.2
  let p (i : (GridVertex × Bool) × (GridVertex × Bool)) :=
    {y : Realization (gridWithFlip c a) |
      CoordinatesIn (T i.1) y.val ∧ CoordinatesIn (U i.2) (f y).val}
  have hclosed (i) : IsClosed (p i) :=
    (isClosed_coordinates continuous_subtype_val (T i.1)).inter
      (isClosed_coordinates (continuous_subtype_val.comp f.continuous) (U i.2))
  have hcover (y : Realization (gridWithFlip c a)) : ∃ i, y ∈ p i := by
    obtain ⟨_, ⟨i, b, rfl⟩, hy⟩ := y.property
    obtain ⟨_, ⟨j, d, rfl⟩, hy'⟩ := (f y).property
    exact ⟨((i,b),(j,d)), hy, hy'⟩
  refine locallyConformal_openPartialHomeomorph_trans u v f p hclosed hcover ?_ hx hx'
  rintro ⟨⟨i, b⟩, ⟨j, d⟩⟩ y ⟨⟨hyu, hyv⟩, hy, hy'⟩ z ⟨⟨hzu, hzv⟩, hz, hz'⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  change CoordinatesIn (T (i,b)) y.val at hy
  change CoordinatesIn (T (i,b)) z.val at hz
  change CoordinatesIn (U (j,d)) (f y).val at hy'
  change CoordinatesIn (U (j,d)) (f z).val at hz'
  by_cases hic : i = c
  · subst i
    by_cases hjc : j = c
    · subst j
      simp only [T, U, Prod.fst, Prod.snd, if_pos rfl] at hy hz hy' hz'
      rw [hu.2 _ ⟨c,b,by simp⟩ _ hyu _ hzu hy hz, hv.2 _ ⟨c,d,by simp⟩ _ hyv _ hzv hy' hz']
      exact (phaseFlip_squaredFaceDist_quad c scaled a b d S hS y z hy hz hy' hz').symm
    · simp only [U, Prod.fst, Prod.snd, if_neg hjc] at hy' hz'
      have hy₀ := phaseFlip_symm_val_of_other c j scaled a d hjc y hy'
      have hz₀ := phaseFlip_symm_val_of_other c j scaled a d hjc z hz'
      rw [hu.2 _ (flip_face_unchanged c j a d hjc) _ hyu _ hzu (hy₀.symm ▸ hy') (hz₀.symm ▸ hz'),
        hv.2 _ (flip_face_unchanged c j (!a) d hjc) _ hyv _ hzv hy' hz',
        hy₀, hz₀]
      exact (flip_squaredFaceDist_other scaled a d S c j hjc _ _).symm
  · simp only [T, Prod.fst, Prod.snd, if_neg hic] at hy hz
    have hy₀ := phaseFlip_val_of_other c i scaled a b hic y hy
    have hz₀ := phaseFlip_val_of_other c i scaled a b hic z hz
    rw [hu.2 _ (flip_face_unchanged c i a b hic) _ hyu _ hzu hy hz,
      hv.2 _ (flip_face_unchanged c i (!a) b hic) _ hyv _ hzv (hy₀.symm ▸ hy) (hz₀.symm ▸ hz)]
    change _ = _
    rw [hy₀, hz₀]
    exact (flip_squaredFaceDist_other scaled a b S c i hic _ _).symm

private theorem sameMetric_compatible {V : Type*} [DecidableEq V] [Finite V]
    {T : Set (Finset V)} {l : Edge T → ℝ}
    (c d : OpenPartialHomeomorph (Realization T) ℂ)
    (hc : IsFlatChart l c) (hd : IsFlatChart l d)
    {x : Realization T} (hcx : x ∈ c.source) (hdx : x ∈ d.source) :
    LocallyHolomorphicOrAntiholomorphic (d ∘ c.symm) (c x) := by
  let p (t : T) := {x : Realization T | CoordinatesIn t.val x.val}
  have hcover (x : Realization T) : ∃ i, x ∈ p i := by
    obtain ⟨t, ht, hx⟩ := x.property
    exact ⟨⟨t, ht⟩, hx⟩
  refine locallyConformal_openPartialHomeomorph_trans c d (Homeomorph.refl _) p
    (fun i => isClosed_coordinates continuous_subtype_val i.val) hcover ?_ hcx hdx
  rintro i x ⟨⟨hxc, hxd⟩, hx⟩ y ⟨⟨hyc, hyd⟩, hy⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  change dist (d x) (d y) ^ 2 = dist (c x) (c y) ^ 2
  rw [hc.2 _ i.property _ hxc _ hyc hx hy, hd.2 _ i.property _ hxd _ hyd hx hy]

private theorem locallyConformal_congr {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) (hf : LocallyHolomorphicOrAntiholomorphic f z) :
    LocallyHolomorphicOrAntiholomorphic g z := by
  rcases hf with hf | hf
  · left
    filter_upwards [hf, h.eventually_nhds] with w hw he
    exact hw.congr_of_eventuallyEq (Filter.Eventually.mono he fun _ hv => hv.symm)
  · right
    filter_upwards [hf, h.eventually_nhds] with w hw he
    exact hw.congr_of_eventuallyEq (Filter.Eventually.mono he fun v hv => congrArg conj hv.symm)

private theorem chart_transition_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X ≃ₜ Y) (g : Y ≃ₜ Z)
    (c : OpenPartialHomeomorph X ℂ) (d : OpenPartialHomeomorph Y ℂ)
    (e : OpenPartialHomeomorph Z ℂ) {x : X}
    (hc : x ∈ c.source) (hd : f x ∈ d.source)
    (hf : LocallyHolomorphicOrAntiholomorphic (d ∘ f ∘ c.symm) (c x))
    (hg : LocallyHolomorphicOrAntiholomorphic (e ∘ g ∘ d.symm) (d (f x))) :
    LocallyHolomorphicOrAntiholomorphic (e ∘ (f.trans g) ∘ c.symm) (c x) := by
  have hcs : ContinuousAt c.symm (c x) :=
    c.symm.continuousOn.continuousAt (c.open_target.mem_nhds (c.map_source hc))
  have hfc : ContinuousAt (f ∘ c.symm) (c x) := f.continuous.continuousAt.comp hcs
  have hd' : (f ∘ c.symm) (c x) ∈ d.source := by simpa [c.left_inv hc] using hd
  have hdf : ContinuousAt (d ∘ f ∘ c.symm) (c x) :=
    (d.continuousOn.continuousAt (d.open_source.mem_nhds hd')).comp hfc
  have hg' : LocallyHolomorphicOrAntiholomorphic (e ∘ g ∘ d.symm) ((d ∘ f ∘ c.symm) (c x)) := by
    simpa [c.left_inv hc] using hg
  apply locallyConformal_congr _ (locallyConformal_comp hdf hf hg')
  filter_upwards [hfc.eventually (d.open_source.mem_nhds hd')] with z hz
  change e (g (d.symm (d (f (c.symm z))))) = e (g (f (c.symm z)))
  rw [d.left_inv (show f (c.symm z) ∈ d.source from hz)]

private theorem conformal_chart_transition {V : Type*} [DecidableEq V] {T : Set (Finset V)}
    (f : Realization T ≃ₜ Realization T) (c d : OpenPartialHomeomorph (Realization T) ℂ)
    {x : Realization T} (hc : x ∈ c.source) (hd : f x ∈ d.source)
    (hh : DifferentiableOn ℂ (d ∘ f ∘ c.symm)
      (c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source))) :
    LocallyHolomorphicOrAntiholomorphic (d ∘ f ∘ c.symm) (c x) := by
  let D := c.target ∩ c.symm ⁻¹' (f ⁻¹' d.source)
  have hD : IsOpen D :=
    c.symm.isOpen_inter_preimage (d.open_source.preimage f.continuous)
  have hx : c x ∈ D := ⟨c.map_source hc, by simpa [c.left_inv hc] using hd⟩
  left
  exact Filter.Eventually.mono (hD.mem_nhds hx) fun z hz => (hh z hz).differentiableAt (hD.mem_nhds hz)

private theorem gridWithFlip_false (c : GridVertex) :
    gridWithFlip c false = grid (fun _ => false) := by
  have hh : (fun u => if u = c then false else false) = fun _ => false := by
    funext u
    split <;> rfl
  rw [gridWithFlip, hh]

private theorem isCompact_grid_realization (T : Set (Finset GridVertex)) :
    IsCompact {p : GridVertex → ℝ | ∃ t ∈ T, CoordinatesIn t p} := by
  let A (t : T) : Set (GridVertex → ℝ) := {p | CoordinatesIn t.val p}
  have hA (t : T) : IsCompact (A t) := by
    apply (isCompact_stdSimplex ℝ GridVertex).of_isClosed_subset (isClosed_coordinates continuous_id t.val)
    intro p hp
    change CoordinatesIn t.val p at hp
    change (∀ v, 0 ≤ p v) ∧ _
    refine ⟨coord_nonneg hp, ?_⟩
    rw [← hp.2.2]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hp.2.1 i hi)).symm
  convert isCompact_iUnion hA using 1
  ext p
  simp [A]

private theorem isVertex_finite {V : Type*} [DecidableEq V] [Finite V] {T : Set (Finset V)} :
    {x : Realization T | IsVertex x}.Finite := by
  have hu (v : V) : Set.Subsingleton {x : Realization T | x.val v = 1} := by
    have value (x : Realization T) (hx : x.val v = 1) :
        ∀ w, x.val w = if w = v then 1 else 0 := by
      obtain ⟨t, ht, hc⟩ := x.property
      have hv : v ∈ t := by by_contra h; linarith [hc.2.1 v h]
      intro w
      by_cases h : w = v
      · simpa [h] using hx
      · simp only [h, if_false]
        by_cases hw : w ∈ t
        · have he : ∑ i ∈ t.erase v, x.val i = 0 := by
            have hh := Finset.sum_erase_add (s := t) (f := x.val) hv
            linarith [hc.2.2]
          have hle : x.val w ≤ ∑ i ∈ t.erase v, x.val i :=
            Finset.single_le_sum (fun i _ => coord_nonneg hc i) (Finset.mem_erase.mpr ⟨h,hw⟩)
          exact le_antisymm (he ▸ hle) (coord_nonneg hc w)
        · exact hc.2.1 w hw
    intro x hx y hy
    exact Subtype.ext (funext fun w => (value x hx w).trans (value y hy w).symm)
  convert Set.finite_iUnion (fun v => (hu v).finite) using 1
  ext x
  simp [IsVertex]

private instance periodThreePositive : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

private abbrev PlainGrid := grid (fun _ => false)

private def cycleWrap (i : Fin 3) (u : ℝ) : AddCircle (3 : ℝ) :=
  ((i.val : ℝ) + u : ℝ)

private noncomputable def cycleSpread (i : Fin 3) (u : ℝ) (j : Fin 3) : ℝ :=
  (1 - u) * pointWeight i j + u * pointWeight (i + 1) j

private theorem cycleWrap_end (i : Fin 3) : cycleWrap i 1 = cycleWrap (i + 1) 0 := by
  have h₃ : ((3 : ℝ) : AddCircle (3 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨1, by simp⟩
  fin_cases i <;> norm_num [cycleWrap, Fin.val_add, h₃]

private theorem cycleSpread_end (i : Fin 3) : cycleSpread i 1 = cycleSpread (i + 1) 0 := by
  funext j
  simp [cycleSpread]

private theorem cycle_successor_ne (i : Fin 3) : i + 1 ≠ i := by
  revert i
  decide

private theorem cycleWrap_eq_iff {i j : Fin 3} {u v : ℝ}
    (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    cycleWrap i u = cycleWrap j v ↔ cycleSpread i u = cycleSpread j v := by
  have strict {a b : Fin 3} {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1) :
      cycleWrap a s = cycleWrap b t ↔ cycleSpread a s = cycleSpread b t := by
    have bound (a : Fin 3) {s : ℝ} (hs : s ∈ Ico 0 1) :
        (a.val : ℝ) + s ∈ Ico (0 : ℝ) (0 + 3) := by
      rcases hs with ⟨hs₁, hs₂⟩
      have ha : (a.val : ℝ) ≤ 2 := by exact_mod_cast (show a.val ≤ 2 by omega)
      exact ⟨by positivity, by linarith⟩
    change ((↑((a.val : ℝ) + s) : AddCircle (3 : ℝ)) = ↑((b.val : ℝ) + t)) ↔ _
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (bound a hs) (bound b ht)]
    constructor
    · intro h
      have hab : a = b := by
        rcases hs with ⟨hs₁, hs₂⟩
        rcases ht with ⟨ht₁, ht₂⟩
        apply Fin.ext
        fin_cases a <;> fin_cases b
        all_goals first | rfl | (norm_num at h; linarith)
      subst b
      have hst : s = t := by linarith
      rw [hst]
    · intro h
      have hab : a = b := by
        by_contra hn
        have hsa := congrFun h a
        have htb := congrFun h b
        have hab' : a = b + 1 := by
          by_contra hn'
          simp [cycleSpread, pointWeight, hn, hn', (cycle_successor_ne a).symm] at hsa
          linarith [hs.2]
        have hba' : b = a + 1 := by
          by_contra hn'
          simp [cycleSpread, pointWeight, Ne.symm hn, hn', (cycle_successor_ne b).symm] at htb
          linarith [ht.2]
        have hbad : ∀ (a b : Fin 3), a = b + 1 → b ≠ a + 1 := by decide
        exact hbad a b hab' hba'
      subst b
      have hst := congrFun h (a + 1)
      simp [cycleSpread, pointWeight, cycle_successor_ne a] at hst
      rw [hst]
  have zero : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  rcases hu.2.lt_or_eq with hu' | rfl <;> rcases hv.2.lt_or_eq with hv' | rfl
  · exact strict ⟨hu.1,hu'⟩ ⟨hv.1,hv'⟩
  · rw [cycleWrap_end, cycleSpread_end]
    exact strict ⟨hu.1,hu'⟩ zero
  · rw [cycleWrap_end, cycleSpread_end]
    exact strict zero ⟨hv.1,hv'⟩
  · simp only [cycleWrap_end, cycleSpread_end]
    exact strict zero zero

private theorem cycleWrap_surjective (x : AddCircle (3 : ℝ)) :
    ∃ (i : Fin 3) (u : ℝ), u ∈ Icc 0 1 ∧ cycleWrap i u = x := by
  let r : ℝ := (AddCircle.equivIco (3 : ℝ) 0 x).val
  have hr : r ∈ Ico (0 : ℝ) (0 + 3) := (AddCircle.equivIco (3 : ℝ) 0 x).property
  have hr' : (r : AddCircle (3 : ℝ)) = x := AddCircle.coe_equivIco
  have h₀ : 0 ≤ r := hr.1
  have h₃ : r < 3 := by simpa using hr.2
  by_cases h₁ : r ≤ 1
  · exact ⟨0, r, ⟨h₀, h₁⟩, by simpa [cycleWrap] using hr'⟩
  by_cases h₂ : r ≤ 2
  · refine ⟨1, r - 1, ⟨by linarith, by linarith⟩, ?_⟩
    have hi : (((1 : Fin 3).val : ℕ) : ℝ) = 1 := by norm_num
    have h : (((1 : Fin 3).val : ℕ) : ℝ) + (r - 1) = r := by rw [hi]; ring
    exact (congrArg (fun s : ℝ => (s : AddCircle (3 : ℝ))) h).trans hr' 
  · refine ⟨2, r - 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hi : (((2 : Fin 3).val : ℕ) : ℝ) = 2 := by norm_num
    have h : (((2 : Fin 3).val : ℕ) : ℝ) + (r - 2) = r := by rw [hi]; ring
    exact (congrArg (fun s : ℝ => (s : AddCircle (3 : ℝ))) h).trans hr' 

private noncomputable def gridWeight (c : GridVertex) (a d e n : ℝ) (w : GridVertex) : ℝ :=
  a * pointWeight c w + d * pointWeight (northeast c) w +
    e * pointWeight (east c) w + n * pointWeight (north c) w

private theorem gridWeight_corners (c : GridVertex) (a d e n : ℝ) :
    gridWeight c a d e n c = a ∧ gridWeight c a d e n (northeast c) = d ∧
    gridWeight c a d e n (east c) = e ∧ gridWeight c a d e n (north c) = n := by
  have h := gridPair_properties c false
  change c ≠ northeast c ∧ c ≠ east c ∧ c ≠ north c ∧
    northeast c ≠ east c ∧ northeast c ≠ north c ∧ east c ≠ north c ∧ _ at h
  simp [gridWeight, pointWeight, h.1, h.1.symm, h.2.1, h.2.1.symm, h.2.2.1, h.2.2.1.symm,
    h.2.2.2.1, h.2.2.2.1.symm, h.2.2.2.2.1, h.2.2.2.2.1.symm,
    h.2.2.2.2.2.1, h.2.2.2.2.2.1.symm]

private theorem gridWeight_off_corners {c w : GridVertex} {a d e n : ℝ} (hw : w ∉ gridCorners c) :
    gridWeight c a d e n w = 0 := by
  simp only [gridCorners, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  simp [gridWeight, pointWeight, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]

private theorem coord_gridWeight {c : GridVertex} {b : Bool} {p : GridVertex → ℝ}
    (hp : CoordinatesIn (gridFace c false b) p) :
    p = gridWeight c (p c) (p (northeast c)) (p (east c)) (p (north c)) := by
  funext w
  obtain ⟨ha,hd,he,hn⟩ := gridWeight_corners c (p c) (p (northeast c)) (p (east c)) (p (north c))
  by_cases hw : w ∈ gridCorners c
  · simp only [gridCorners, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [ha.symm, hd.symm, he.symm, hn.symm]
  · rw [gridWeight_off_corners hw, hp.2.1 _ (fun h => hw (gridFace_subset_corners c false b h))]

private theorem coord_cell_sum {c : GridVertex} {b : Bool} {p : GridVertex → ℝ}
    (hp : CoordinatesIn (gridFace c false b) p) :
    p c + p (northeast c) + p (east c) + p (north c) = 1 := by
  have hc := (coord_mono hp (gridFace_subset_corners c false b)).2.2
  rw [gridCorners_eq_image, Finset.sum_image (fun i _ j _ h => corner_injective c h),
    Fin.sum_univ_four] at hc
  exact hc

private theorem coord_cell_off_diagonal {c : GridVertex} {b : Bool} {p : GridVertex → ℝ}
    (hp : CoordinatesIn (gridFace c false b) p) : p (east c) = 0 ∨ p (north c) = 0 := by
  apply zero_of_pair_not_subset hp
  rw [← show (gridPair c true).1 = east c from rfl, ← show (gridPair c true).2 = north c from rfl]
  simp [gridPair_subset_iff]

private def rowWeights (p : GridVertex → ℝ) (i : Fin 3) : ℝ := ∑ j : Fin 3, p (i,j)
private def colWeights (p : GridVertex → ℝ) (j : Fin 3) : ℝ := ∑ i : Fin 3, p (i,j)

private theorem sum_pointWeight_row (c : GridVertex) (i : Fin 3) :
    (∑ j : Fin 3, pointWeight c (i,j)) = pointWeight c.1 i := by
  simp [pointWeight, Prod.ext_iff, Finset.sum_ite, ite_and]

private theorem sum_pointWeight_col (c : GridVertex) (j : Fin 3) :
    (∑ i : Fin 3, pointWeight c (i,j)) = pointWeight c.2 j := by
  simp [pointWeight, Prod.ext_iff, Finset.sum_ite, ite_and, and_comm]

private def cellX (c : GridVertex) (p : GridVertex → ℝ) : ℝ := p (northeast c) + p (east c)
private def cellY (c : GridVertex) (p : GridVertex → ℝ) : ℝ := p (northeast c) + p (north c)

private theorem coord_cell_marginals {c : GridVertex} {b : Bool} {p : GridVertex → ℝ}
    (hp : CoordinatesIn (gridFace c false b) p) :
    cellX c p ∈ Icc 0 1 ∧ cellY c p ∈ Icc 0 1 ∧
    rowWeights p = cycleSpread c.1 (cellX c p) ∧
    colWeights p = cycleSpread c.2 (cellY c p) := by
  have hsum := coord_cell_sum hp
  have ha := coord_nonneg hp c
  have hd := coord_nonneg hp (northeast c)
  have he := coord_nonneg hp (east c)
  have hn := coord_nonneg hp (north c)
  refine ⟨⟨add_nonneg hd he, ?_⟩, ⟨add_nonneg hd hn, ?_⟩, ?_, ?_⟩
  · unfold cellX
    linarith
  · unfold cellY
    linarith
  · funext i
    conv_lhs => rw [coord_gridWeight hp]
    simp only [rowWeights, gridWeight, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_pointWeight_row, east, north, northeast]
    unfold cycleSpread cellX
    have h : p c + p (north c) = 1 - (p (northeast c) + p (east c)) := by linarith
    rw [← h]
    simp only [east, north, northeast]
    ring
  · funext j
    conv_lhs => rw [coord_gridWeight hp]
    simp only [colWeights, gridWeight, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_pointWeight_col, east, north, northeast]
    unfold cycleSpread cellY
    have h : p c + p (east c) = 1 - (p (northeast c) + p (north c)) := by linarith
    rw [← h]
    simp only [east, north, northeast]
    ring

private theorem coord_cell_diagonal {c : GridVertex} {b : Bool} {p : GridVertex → ℝ}
    (hp : CoordinatesIn (gridFace c false b) p) :
    p (northeast c) = min (cellX c p) (cellY c p) := by
  rcases coord_cell_off_diagonal hp with h | h
  · simp [cellX, cellY, h, min_eq_left (le_add_of_nonneg_right (coord_nonneg hp _))]
  · simp [cellX, cellY, h, min_eq_right (le_add_of_nonneg_right (coord_nonneg hp _))]

private theorem coord_cell_eq {c : GridVertex} {b b' : Bool} {p q : GridVertex → ℝ}
    (hp : CoordinatesIn (gridFace c false b) p) (hq : CoordinatesIn (gridFace c false b') q)
    (hx : cellX c p = cellX c q) (hy : cellY c p = cellY c q) : p = q := by
  have hd : p (northeast c) = q (northeast c) := by
    rw [coord_cell_diagonal hp, coord_cell_diagonal hq, hx, hy]
  unfold cellX at hx
  unfold cellY at hy
  have he : p (east c) = q (east c) := by linarith
  have hn : p (north c) = q (north c) := by linarith
  have ha : p c = q c := by linarith [coord_cell_sum hp, coord_cell_sum hq]
  calc
    p = _ := coord_gridWeight hp
    _ = q := by rw [ha, hd, he, hn, ← coord_gridWeight hq]

private theorem shared_cycle_vertices (i j : Fin 3) (h : i ≠ j) :
    ∃ k, ∀ z, (z = i ∨ z = i + 1) → (z = j ∨ z = j + 1) → z = k := by
  revert i j
  decide

private theorem corner_in_cycle_axes (c w : GridVertex) (h : w ∈ gridCorners c) :
    (w.1 = c.1 ∨ w.1 = c.1 + 1) ∧ (w.2 = c.2 ∨ w.2 = c.2 + 1) := by
  revert c w
  decide

private theorem gridMatrix_eq_of_single_row {p q : GridVertex → ℝ} {i j : Fin 3}
    (hij : i ≠ j) (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (hp₀ : ∀ w, ¬ (w.1 = i ∨ w.1 = i + 1) → p w = 0)
    (hq₀ : ∀ w, ¬ (w.1 = j ∨ w.1 = j + 1) → q w = 0)
    (hrow : rowWeights p = rowWeights q) (hcol : colWeights p = colWeights q) : p = q := by
  obtain ⟨k, hk⟩ := shared_cycle_vertices i j hij
  have hzero (r : Fin 3) (hr : r ≠ k) : ∀ s, p (r,s) = 0 ∧ q (r,s) = 0 := by
    have hs := congrFun hrow r
    have hpl (s : Fin 3) : p (r,s) ≤ rowWeights p r :=
      Finset.single_le_sum (fun z _ => hp (r,z)) (Finset.mem_univ s)
    have hql (s : Fin 3) : q (r,s) ≤ rowWeights q r :=
      Finset.single_le_sum (fun z _ => hq (r,z)) (Finset.mem_univ s)
    by_cases hr' : r = i ∨ r = i + 1
    · have hn : ¬ (r = j ∨ r = j + 1) := fun h => hr (hk r hr' h)
      have hq' (s : Fin 3) : q (r,s) = 0 := hq₀ _ hn
      have hz : rowWeights q r = 0 := by simp [rowWeights, hq']
      exact fun s => ⟨le_antisymm ((hpl s).trans_eq (hs.trans hz)) (hp (r,s)), hq' s⟩
    · have hp' (s : Fin 3) : p (r,s) = 0 := hp₀ _ hr'
      have hz : rowWeights p r = 0 := by simp [rowWeights, hp']
      exact fun s => ⟨hp' s, le_antisymm ((hql s).trans_eq (hs.symm.trans hz)) (hq (r,s))⟩
  funext w
  rcases w with ⟨r,s⟩
  by_cases hr : r = k
  · subst r
    have hh := congrFun hcol s
    unfold colWeights at hh
    rw [Finset.sum_eq_single k (fun i _ hi => (hzero i hi s).1) (by simp),
      Finset.sum_eq_single k (fun i _ hi => (hzero i hi s).2) (by simp)] at hh
    exact hh
  · exact (hzero r hr s).1.trans (hzero r hr s).2.symm

/-- Within a cell the diagonal fixes the barycentric coordinates from the two marginals.
Across distinct cells one marginal is supported at a single coordinate, and the other
marginal gives the weights along the shared edge. -/
private theorem coord_eq_of_marginals {c c' : GridVertex} {b b' : Bool} {p q : GridVertex → ℝ}
    (hp : CoordinatesIn (gridFace c false b) p) (hq : CoordinatesIn (gridFace c' false b') q)
    (hx : rowWeights p = rowWeights q) (hy : colWeights p = colWeights q) : p = q := by
  have hp₀ (w : GridVertex) (hw : w ∉ gridCorners c) : p w = 0 :=
    hp.2.1 w fun h => hw (gridFace_subset_corners c false b h)
  have hq₀ (w : GridVertex) (hw : w ∉ gridCorners c') : q w = 0 :=
    hq.2.1 w fun h => hw (gridFace_subset_corners c' false b' h)
  by_cases h₁ : c.1 = c'.1
  · by_cases h₂ : c.2 = c'.2
    · have hc : c = c' := Prod.ext h₁ h₂
      subst c'
      rw [(coord_cell_marginals hp).2.2.1, (coord_cell_marginals hq).2.2.1] at hx
      rw [(coord_cell_marginals hp).2.2.2, (coord_cell_marginals hq).2.2.2] at hy
      have h₁ := congrFun hx (c.1 + 1)
      have h₂ := congrFun hy (c.2 + 1)
      simp only [cycleSpread, pointWeight, cycle_successor_ne, if_false, if_true, mul_zero,
        mul_one, zero_add] at h₁ h₂
      exact coord_cell_eq hp hq h₁ h₂
    · let swap (p : GridVertex → ℝ) (w : GridVertex) := p w.swap
      have hh : swap p = swap q :=
        gridMatrix_eq_of_single_row h₂ (fun w => coord_nonneg hp w.swap)
          (fun w => coord_nonneg hq w.swap)
          (fun w hw => hp₀ w.swap fun h => hw (corner_in_cycle_axes _ _ h).2)
          (fun w hw => hq₀ w.swap fun h => hw (corner_in_cycle_axes _ _ h).2)
          hy hx
      exact funext fun w => congrFun hh w.swap
  · exact gridMatrix_eq_of_single_row h₁ (coord_nonneg hp) (coord_nonneg hq)
      (fun w hw => hp₀ w fun h => hw (corner_in_cycle_axes _ _ h).1)
      (fun w hw => hq₀ w fun h => hw (corner_in_cycle_axes _ _ h).1) hx hy

private theorem gridWeight_in_corners (c : GridVertex) {a d e n : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) (hn : 0 ≤ n) (hsum : a + d + e + n = 1) :
    CoordinatesIn (gridCorners c) (gridWeight c a d e n) := by
  have nonneg (v w : GridVertex) : 0 ≤ pointWeight v w := by unfold pointWeight; split <;> norm_num
  refine ⟨fun w _ => ?_, fun w hw => gridWeight_off_corners hw, ?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg ha (nonneg _ _))
      (mul_nonneg hd (nonneg _ _))) (mul_nonneg he (nonneg _ _))) (mul_nonneg hn (nonneg _ _))
  · rw [gridCorners_eq_image, Finset.sum_image (fun i _ j _ h => corner_injective c h),
      Fin.sum_univ_four]
    obtain ⟨ha',hd',he',hn'⟩ := gridWeight_corners c a d e n
    change gridWeight c a d e n c + gridWeight c a d e n (northeast c) +
      gridWeight c a d e n (east c) + gridWeight c a d e n (north c) = 1
    rwa [ha',hd',he',hn']

private theorem face_complement (c w : GridVertex) (b : Bool) :
    w ∈ gridCorners c → w ∉ gridFace c false b → w = if b then east c else north c := by
  revert c w b
  decide

private theorem exists_cell_point (c : GridVertex) {u v : ℝ}
    (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    ∃ (b : Bool) (p : Realization PlainGrid), CoordinatesIn (gridFace c false b) p.val ∧
      cellX c p.val = u ∧ cellY c p.val = v := by
  have aux (b : Bool) (a d e n : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) (hn : 0 ≤ n)
      (hsum : a + d + e + n = 1) (hz : (if b then e else n) = 0) (hx : d + e = u) (hy : d + n = v) :
      ∃ p : Realization PlainGrid, CoordinatesIn (gridFace c false b) p.val ∧
        cellX c p.val = u ∧ cellY c p.val = v := by
    let w := gridWeight c a d e n
    obtain ⟨_, hd',he',hn'⟩ := gridWeight_corners c a d e n
    have hw : CoordinatesIn (gridFace c false b) w := by
      apply coord_restrict (gridWeight_in_corners c ha hd he hn hsum) (gridFace_subset_corners c false b)
      intro z h₁ h₂
      rw [face_complement c z b h₁ h₂]
      cases b <;> first | simpa [w, he'] using hz | simpa [w, hn'] using hz
    exact ⟨⟨w, _, ⟨c,b,rfl⟩, hw⟩, hw, by simpa [cellX, w, hd', he'] using hx,
      by simpa [cellY, w, hd', hn'] using hy⟩
  rcases le_total u v with huv | hvu
  · exact ⟨true, aux true (1-v) u 0 (v-u) (sub_nonneg.mpr hv.2) hu.1 le_rfl
      (sub_nonneg.mpr huv) (by ring) rfl (by ring) (by ring)⟩
  · exact ⟨false, aux false (1-u) v (u-v) 0 (sub_nonneg.mpr hu.2) hv.1
      (sub_nonneg.mpr hvu) le_rfl (by ring) rfl (by ring) (by ring)⟩

private def cellTorus (c : GridVertex) (p : GridVertex → ℝ) : GridTorus :=
  (cycleWrap c.1 (cellX c p), cycleWrap c.2 (cellY c p))

private theorem plainGrid_cover (p : Realization PlainGrid) :
    ∃ i : GridVertex × Bool, CoordinatesIn (gridFace i.1 false i.2) p.val := by
  obtain ⟨_, ⟨c,b,rfl⟩, hp⟩ := p.property
  exact ⟨(c,b), hp⟩

private noncomputable def gridToTorus (p : Realization PlainGrid) : GridTorus :=
  cellTorus (plainGrid_cover p).choose.1 p.val

private theorem gridToTorus_eq {p : Realization PlainGrid} {c : GridVertex} {b : Bool}
    (hp : CoordinatesIn (gridFace c false b) p.val) :
    gridToTorus p = cellTorus c p.val := by
  obtain ⟨hx,hy,hr,hc⟩ := coord_cell_marginals (plainGrid_cover p).choose_spec
  obtain ⟨hx',hy',hr',hc'⟩ := coord_cell_marginals hp
  exact Prod.ext ((cycleWrap_eq_iff hx hx').mpr (hr.symm.trans hr'))
    ((cycleWrap_eq_iff hy hy').mpr (hc.symm.trans hc'))

private theorem gridToTorus_bijective : Function.Bijective gridToTorus := by
  constructor
  · intro p q h
    obtain ⟨⟨c,b⟩, hp⟩ := plainGrid_cover p
    obtain ⟨⟨d,e⟩, hq⟩ := plainGrid_cover q
    rw [gridToTorus_eq hp, gridToTorus_eq hq] at h
    obtain ⟨hx,hy,hr,hc⟩ := coord_cell_marginals hp
    obtain ⟨hx',hy',hr',hc'⟩ := coord_cell_marginals hq
    refine Subtype.ext (coord_eq_of_marginals hp hq ?_ ?_)
    · rw [hr, hr']
      exact (cycleWrap_eq_iff hx hx').mp (congrArg Prod.fst h)
    · rw [hc, hc']
      exact (cycleWrap_eq_iff hy hy').mp (congrArg Prod.snd h)
  · intro ⟨x,y⟩
    obtain ⟨i,u,hu,hx⟩ := cycleWrap_surjective x
    obtain ⟨j,v,hv,hy⟩ := cycleWrap_surjective y
    obtain ⟨b,p,hp,hu',hv'⟩ := exists_cell_point (i,j) hu hv
    exact ⟨p, (gridToTorus_eq hp).trans (by simp [cellTorus, hu', hv', hx, hy])⟩

private theorem gridToTorus_continuous : Continuous gridToTorus := by
  let A (i : GridVertex × Bool) : Set (Realization PlainGrid) :=
    {p | CoordinatesIn (gridFace i.1 false i.2) p.val}
  have hA : ⋃ i, A i = univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨i, hi⟩ := plainGrid_cover p
    exact mem_iUnion.mpr ⟨i,hi⟩
  refine (locallyFinite_of_finite A).continuous hA
    (fun i => isClosed_coordinates continuous_subtype_val _) ?_
  intro i
  have hc : Continuous (fun p : Realization PlainGrid => cellTorus i.1 p.val) := by
    have hq := (AddCircle.isLocalHomeomorph_coe (3 : ℝ)).continuous
    unfold cellTorus cycleWrap cellX cellY
    have he (v : GridVertex) : Continuous (fun p : Realization PlainGrid => p.val v) :=
      (continuous_apply v).comp continuous_subtype_val
    exact (hq.comp (continuous_const.add ((he _).add (he _)))).prodMk
      (hq.comp (continuous_const.add ((he _).add (he _))))
  exact hc.continuousOn.congr (fun p hp => gridToTorus_eq (show CoordinatesIn (gridFace i.1 false i.2) p.val from hp))

private noncomputable def gridHomeo : Realization PlainGrid ≃ₜ GridTorus := by
  letI : CompactSpace (Realization PlainGrid) := isCompact_iff_compactSpace.mp (isCompact_grid_realization PlainGrid)
  let e := Equiv.ofBijective gridToTorus gridToTorus_bijective
  exact Continuous.homeoOfEquivCompactToT2 (f := e) gridToTorus_continuous

private theorem gridHomeo_eq {p : Realization PlainGrid} {c : GridVertex} {b : Bool}
    (hp : CoordinatesIn (gridFace c false b) p.val) :
    gridHomeo p = cellTorus c p.val := gridToTorus_eq hp

private noncomputable def endpointK (r : Bool) : ℝ := if r then 1 / 8 else 0
private noncomputable def endpointH (r : Bool) : ℝ := if r then rhombusHeight else 1
private def endpointSet (r : Bool) : Finset GridVertex := if r then Finset.univ else ∅
private noncomputable def endpointLength (r : Bool) (e : Edge PlainGrid) : ℝ :=
  gridLength (endpointSet r) e.val

private theorem endpointH_ne (r : Bool) : endpointH r ≠ 0 := by
  cases r <;> simp [endpointH, rhombusHeight_ne]

private noncomputable def endpointWrap (r : Bool) : ℂ → GridTorus :=
  torusWrap (endpointK r) (endpointH r) (endpointH_ne r)

private noncomputable def endpointPosition (k h : ℝ) (c w : GridVertex) : ℂ :=
  torusPlane k h (if w.1 = c.1 then 0 else 1, if w.2 = c.2 then 0 else 1)

private theorem endpointPosition_corners (k h : ℝ) (c : GridVertex) :
    endpointPosition k h c c = 0 ∧
    endpointPosition k h c (northeast c) = ⟨1+k,h⟩ ∧
    endpointPosition k h c (east c) = 1 ∧
    endpointPosition k h c (north c) = ⟨k,h⟩ := by
  simp [endpointPosition, torusPlane, east, north, northeast, cycle_successor_ne,
    Complex.ext_iff]

private theorem endpointPosition_sq (r : Bool) (c : GridVertex) (i j : Fin 4) (hij : i ≠ j)
    (hfd : ({i,j} : Finset (Fin 4)) ≠ {2,3}) :
    dist (endpointPosition (endpointK r) (endpointH r) c (corner c i))
      (endpointPosition (endpointK r) (endpointH r) c (corner c j)) ^ 2 =
      if ({i,j} : Finset (Fin 4)) = {0,1} then (if r then 9/4 else 2) else 1 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  obtain ⟨ha, hd, he, hn⟩ := endpointPosition_corners (endpointK r) (endpointH r) c
  cases r <;> fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim | exact (hfd (by decide)).elim | skip
  all_goals
    unfold corner
    repeat first
      | rw [if_pos (by decide)]
      | rw [if_neg (by decide)]
  all_goals
    simp only [ha, hd, he, hn]
    simp only [endpointK, endpointH, rhombusHeight, Bool.false_eq_true,
      if_false, if_true, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im]
    norm_num <;> nlinarith only [hs]

private theorem endpoint_edge_sq (r b : Bool) (c i j : GridVertex)
    (hi : i ∈ gridFace c false b) (hj : j ∈ gridFace c false b) :
    edgeLength (endpointLength r) i j ^ 2 =
      dist (endpointPosition (endpointK r) (endpointH r) c i)
        (endpointPosition (endpointK r) (endpointH r) c j) ^ 2 := by
  by_cases hij : i = j
  · subst j
    simp [edgeLength_self_eq_zero]
  have hface : gridFace c false b ∈ PlainGrid := ⟨c,b,rfl⟩
  have hsub : ({i,j} : Finset GridVertex) ⊆ gridFace c false b := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hne (v : GridVertex) (he : diagonal v = ({i,j} : Finset GridVertex)) : v = c :=
    (diagonal_subset_gridFace.mp (he ▸ hsub)).1
  have hfd : ({i,j} : Finset GridVertex) ≠ flippedDiagonal c := by
    intro h
    have hh := flippedDiagonal_subset_gridFace.mp (h ▸ hsub)
    simp at hh
  have hi' := gridFace_subset_corners c false b hi
  have hj' := gridFace_subset_corners c false b hj
  rw [gridCorners_eq_image] at hi' hj'
  obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hi'
  obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hj'
  obtain ⟨hd, hf, _⟩ := quad_edge_class c i' j'
  rw [endpointPosition_sq r c i' j' (fun h => hij (congrArg _ h)) (fun h => hfd (hf.mpr h)),
    length_faceEdge _ hface hi hj hij]
  simp only [← hd]
  let e : Finset GridVertex := {corner c i', corner c j'}
  change gridLength (endpointSet r) e ^ 2 = if e = diagonal c then (if r then 9/4 else 2) else 1
  by_cases h : e = diagonal c
  · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    cases r <;> simp [h, gridLength_eq_diagonal, endpointSet, hs] <;> norm_num
  · have hn : ¬ ∃ v, diagonal v = e := fun ⟨v, hv⟩ => h (hv.symm.trans (congrArg diagonal (hne v hv)))
    have hn' : ¬ ∃ v ∈ endpointSet r, diagonal v = e := fun ⟨v, _, hv⟩ => hn ⟨v, hv⟩
    simp [gridLength, h, hn, hn']

private theorem endpoint_barycenter (k h : ℝ) {c : GridVertex} {b : Bool}
    {p : GridVertex → ℝ} (hp : CoordinatesIn (gridFace c false b) p) :
    barycenter (gridFace c false b) (endpointPosition k h c) p = torusPlane k h (cellX c p, cellY c p) := by
  obtain ⟨ha, hd, he, hn⟩ := endpointPosition_corners k h c
  rw [barycenter_mono hp (gridFace_subset_corners c false b), barycenter, gridCorners_eq_image,
    Finset.sum_image (fun i _ j _ h => corner_injective c h), Fin.sum_univ_four]
  change (p c : ℂ) * endpointPosition k h c c +
    (p (northeast c) : ℂ) * endpointPosition k h c (northeast c) +
    (p (east c) : ℂ) * endpointPosition k h c (east c) +
    (p (north c) : ℂ) * endpointPosition k h c (north c) = _
  rw [ha, hd, he, hn]
  apply Complex.ext <;>
    simp [torusPlane, cellX, cellY, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im] <;> ring

private noncomputable def faceLift (k h : ℝ) (c : GridVertex) (p : Realization PlainGrid) : ℂ :=
  torusPlane k h ((c.1.val : ℝ) + cellX c p.val, (c.2.val : ℝ) + cellY c p.val)

private theorem continuous_faceLift (k h : ℝ) (hh : h ≠ 0) (c : GridVertex) :
    Continuous (faceLift k h c) := by
  change Continuous ((torusCoords k h hh).symm ∘ fun p : Realization PlainGrid =>
    ((c.1.val : ℝ) + cellX c p.val, (c.2.val : ℝ) + cellY c p.val))
  apply (torusCoords k h hh).continuous_invFun.comp
  unfold cellX cellY
  have he (v : GridVertex) : Continuous (fun p : Realization PlainGrid => p.val v) :=
    (continuous_apply v).comp continuous_subtype_val
  exact (continuous_const.add ((he _).add (he _))).prodMk
    (continuous_const.add ((he _).add (he _)))

private theorem wrap_faceLift (k h : ℝ) (hh : h ≠ 0) {c : GridVertex} {b : Bool} {p : Realization PlainGrid}
    (hp : CoordinatesIn (gridFace c false b) p.val) :
    torusWrap k h hh (faceLift k h c p) = gridHomeo p := by
  rw [gridHomeo_eq hp]
  change torusQuotient (torusCoords k h hh ((torusCoords k h hh).symm _)) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

private theorem endpoint_faceLift_dist (r : Bool) {c : GridVertex} {b : Bool} {p q : Realization PlainGrid}
    (hp : CoordinatesIn (gridFace c false b) p.val) (hq : CoordinatesIn (gridFace c false b) q.val) :
    dist (faceLift (endpointK r) (endpointH r) c p) (faceLift (endpointK r) (endpointH r) c q) ^ 2 =
      squaredFaceDist (endpointLength r) (gridFace c false b) p.val q.val := by
  rw [squaredFaceDist_eq_dist_barycenter hp hq (fun i hi j hj => endpoint_edge_sq r b c i j hi hj),
    endpoint_barycenter _ _ hp, endpoint_barycenter _ _ hq]
  congr 1
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  apply Complex.ext <;>
    simp [faceLift, torusPlane, Complex.sub_re, Complex.sub_im] <;> ring

private theorem torusWrap_add (k h : ℝ) (hh : h ≠ 0) (z w : ℂ) :
    torusWrap k h hh (z + w) = torusWrap k h hh z + torusWrap k h hh w := by
  have H : torusCoords k h hh (z + w) = torusCoords k h hh z + torusCoords k h hh w := by
    apply Prod.ext <;> simp [torusCoords, Complex.add_re, Complex.add_im, add_div] <;> ring
  change torusQuotient (torusCoords k h hh (z + w)) = _
  rw [H]
  exact Prod.ext (AddCircle.coe_add (3 : ℝ) _ _) (AddCircle.coe_add (3 : ℝ) _ _)

private theorem torusWrap_surjective (k h : ℝ) (hh : h ≠ 0) :
    Function.Surjective (torusWrap k h hh) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨(torusCoords k h hh).symm (a,b), ?_⟩
  change torusQuotient (torusCoords k h hh ((torusCoords k h hh).symm (a,b))) = _
  rw [Homeomorph.apply_symm_apply]
  exact Prod.ext ha hb

private theorem chart_for_torusWrap {X : Type*} [TopologicalSpace X] (G : X ≃ₜ GridTorus)
    (k h : ℝ) (hh : h ≠ 0) (x : X) :
    ∃ c : OpenPartialHomeomorph X ℂ, x ∈ c.source ∧
      ∀ y ∈ c.source, torusWrap k h hh (c y) = G y := by
  obtain ⟨z,hz⟩ := torusWrap_surjective k h hh (G x)
  obtain ⟨e,he,hW⟩ := localHomeomorph_torusWrap k h hh z
  refine ⟨G.transOpenPartialHomeomorph e.symm, ?_, ?_⟩
  · change G x ∈ e.target
    rw [← hz, hW]
    exact e.map_source he
  · intro y hy
    change G y ∈ e.target at hy
    change torusWrap k h hh (e.symm (G y)) = G y
    rw [hW, e.right_inv hy]

private theorem endpoint_chart (r : Bool) (x : Realization PlainGrid) (hx : ¬ IsVertex x) :
    ∃ c : OpenPartialHomeomorph (Realization PlainGrid) ℂ,
      IsFlatChart (endpointLength r) c ∧ x ∈ c.source ∧
      ∀ y ∈ c.source, endpointWrap r (c y) = gridHomeo y := by
  let k := endpointK r
  let h := endpointH r
  let hh := endpointH_ne r
  let W := torusWrap k h hh
  obtain ⟨c,hc,hcW⟩ := chart_for_torusWrap gridHomeo k h hh x
  obtain ⟨U,hU,hxU,hWU⟩ := (localHomeomorph_torusWrap k h hh).isLocallyInjective (c x)
  let A (i : GridVertex × Bool) : Set (Realization PlainGrid) :=
    {p | CoordinatesIn (gridFace i.1 false i.2) p.val}
  let L (i : GridVertex × Bool) := faceLift k h i.1
  let d (i : GridVertex × Bool) := c x - L i x
  have hA (i : GridVertex × Bool) : IsClosed (A i) := isClosed_coordinates continuous_subtype_val _
  have hca : ContinuousAt c x := c.continuousOn.continuousAt (c.open_source.mem_nhds hc)
  have horient (i : GridVertex × Bool) : ∀ᶠ y in 𝓝 x, y ∈ A i → c y = L i y + d i := by
    by_cases hxi : x ∈ A i
    · have hzero : W (d i) = 0 := by
        have heq : W (L i x) = W (c x) := (wrap_faceLift k h hh hxi).trans (hcW _ hc).symm
        have hadd := torusWrap_add k h hh (L i x) (d i)
        change W (L i x + d i) = W (L i x) + W (d i) at hadd
        rwa [show L i x + d i = c x by dsimp [d]; abel, heq, eq_comm, add_eq_left] at hadd
      have hl : ContinuousAt (fun y => L i y + d i) x :=
        ((continuous_faceLift k h hh i.1).add continuous_const).continuousAt
      have hld : L i x + d i ∈ U := by
        convert hxU using 1
        dsimp [d]
        abel
      filter_upwards [c.open_source.mem_nhds hc, hca.eventually (hU.mem_nhds hxU),
        hl.eventually (hU.mem_nhds hld)] with y hy hyU hyL hyi
      apply hWU hyU hyL
      change torusWrap k h hh (c y) = torusWrap k h hh (L i y + d i)
      change torusWrap k h hh (d i) = 0 at hzero
      rw [torusWrap_add k h hh, hzero, add_zero]
      exact (hcW _ hy).trans (wrap_faceLift k h hh hyi).symm
    · filter_upwards [(hA i).isOpen_compl.mem_nhds hxi] with y hy hyi
      exact (hy hyi).elim
  have hstar := (Filter.eventually_all (ι := GridVertex × Bool)).mpr horient
  obtain ⟨O,hO,hOpen,hxO⟩ := eventually_nhds_iff.mp hstar
  let N : Set (Realization PlainGrid) := O ∩ {p | IsVertex p}ᶜ
  have hN : IsOpen N := hOpen.inter isVertex_finite.isClosed.isOpen_compl
  refine ⟨c.restrOpen N hN, ?_, ⟨hc, hxO, hx⟩, ?_⟩
  · refine ⟨fun p hp => hp.2.2, ?_⟩
    rintro _ ⟨i,b,rfl⟩ p hp q hq hp' hq'
    change dist (c p) (c q) ^ 2 = _
    rw [hO p hp.2.1 (i,b) hp', hO q hq.2.1 (i,b) hq', dist_add_right]
    exact endpoint_faceLift_dist r hp' hq'
  · exact fun p hp => hcW p hp.1

private theorem isSurface_grid_of_homeo (flip : GridVertex → Bool)
    (G : Realization (grid flip) ≃ₜ GridTorus) : IsSurfaceTriangulation (grid flip) := by
  refine ⟨?_, fun _ => Set.toFinite _, G.secondCountableTopology, ?_⟩
  · rintro _ ⟨c,b,rfl⟩
    exact card_gridFace c _ b
  · intro x
    obtain ⟨c,hc,_⟩ := chart_for_torusWrap G 0 1 one_ne_zero x
    exact ⟨c,hc⟩

private theorem isSurface_plainGrid : IsSurfaceTriangulation PlainGrid :=
  isSurface_grid_of_homeo _ gridHomeo

private noncomputable def gridWithFlipFalseHomeo (c : GridVertex) :
    Realization (gridWithFlip c false) ≃ₜ Realization PlainGrid := by
  rw [gridWithFlip_false]
  exact Homeomorph.refl _

private theorem isSurface_gridWithFlip (c : GridVertex) (a : Bool) :
    IsSurfaceTriangulation (gridWithFlip c a) := by
  cases a
  · simpa only [gridWithFlip_false] using isSurface_plainGrid
  · exact isSurface_grid_of_homeo _
      ((phaseFlip c false true).trans ((gridWithFlipFalseHomeo c).trans gridHomeo))

private def GridRescalingClaim : Prop :=
  ∀ (T : Set (Finset GridVertex)), IsSurfaceTriangulation T →
    ∀ (l : Edge T → ℝ), IsDiscreteMetric l →
      ∀ (v : GridVertex), (∃ t ∈ T, v ∈ t) →
        ∀ (a : ℝ), 0 < a → IsDiscreteMetric (rescale l v a) →
          ConformallyEquivalent l (rescale l v a)

/-- Outside a finite set we can use any flat chart on the target. Pulling back its
chart compatibility through each map lets us compose the rescalings and flips. -/
private def ConformalChain {T : Set (Finset GridVertex)} (l m : Edge T → ℝ) : Prop :=
  ∃ f : Realization T ≃ₜ Realization T, ∃ E : Set (Realization T), E.Finite ∧
    ∀ x ∉ E, ∀ d : OpenPartialHomeomorph (Realization T) ℂ, IsFlatChart m d →
      f x ∈ d.source →
      ∃ c : OpenPartialHomeomorph (Realization T) ℂ, IsFlatChart l c ∧ x ∈ c.source ∧
        LocallyHolomorphicOrAntiholomorphic (d ∘ f ∘ c.symm) (c x)

private theorem conformalChain_refl {T : Set (Finset GridVertex)} (l : Edge T → ℝ) :
    ConformalChain l l := by
  refine ⟨Homeomorph.refl _, ∅, Set.finite_empty, fun x _ d hd hx => ⟨d,hd,hx,?_⟩⟩
  exact sameMetric_compatible d d hd hd hx hx

private theorem conformalChain_trans {T : Set (Finset GridVertex)} {l m n : Edge T → ℝ}
    (h₁ : ConformalChain l m) (h₂ : ConformalChain m n) : ConformalChain l n := by
  obtain ⟨f,E,hE,hf⟩ := h₁
  obtain ⟨g,F,hF,hg⟩ := h₂
  refine ⟨f.trans g, E ∪ f ⁻¹' F, hE.union (hF.preimage f.injective.injOn), ?_⟩
  intro x hx d hd hxd
  obtain ⟨b,hb,hxb,hgb⟩ := hg (f x) (fun h => hx (Or.inr h)) d hd hxd
  obtain ⟨a,ha,hxa,hfa⟩ := hf x (fun h => hx (Or.inl h)) b hb hxb
  exact ⟨a,ha,hxa,chart_transition_comp f g a b d hxa hxb hfa hgb⟩

private def GridConformalChain (T : Set (Finset GridVertex)) (A B : Finset GridVertex) : Prop :=
  ConformalChain (fun e : Edge T => gridLength A e.val) (fun e : Edge T => gridLength B e.val)

private theorem grid_phase_step (h : GridRescalingClaim) (S : Finset GridVertex) (c : GridVertex)
    (hc : c ∉ S) : GridConformalChain (gridWithFlip c false) S (insert c S) := by
  let T := gridWithFlip c false
  let U := gridWithFlip c true
  let l : Edge T → ℝ := fun e => gridLength S e.val
  let m : Edge U → ℝ := fun e => afterFlipLength S c e.val
  let a := Real.sqrt 2
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have ha₁ : 1 ≤ a := (gridLength_bounds ∅ (diagonal c)).1.trans_eq
    (by simp [a, gridLength_eq_diagonal])
  have ha₂ : a < 2 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [a]
    nlinarith
  have hTl : IsDiscreteMetric l := discreteMetric_of_interval (fun e => gridLength_bounds S e.val)
  have hUl : IsDiscreteMetric m := discreteMetric_of_interval (fun e => afterFlipLength_bounds S c e.val)
  have hTs : IsDiscreteMetric (rescale l c a) :=
    scaled_discreteMetric_of_interval (fun e => gridLength_bounds S e.val) c ha₁ ha₂
  have hUs : IsDiscreteMetric (rescale m c a) :=
    scaled_discreteMetric_of_interval (fun e => afterFlipLength_bounds S c e.val) c ha₁ ha₂
  have hUi : IsDiscreteMetric (rescale (rescale m c a) c a⁻¹) := by
    rw [rescale_inverse _ _ ha.ne']
    exact hUl
  obtain ⟨f,hf⟩ := h T (isSurface_gridWithFlip c false) l hTl c
    (vertex_mem_grid _ c) a ha hTs
  have hg' := h U (isSurface_gridWithFlip c true) (rescale m c a) hUs c
    (vertex_mem_grid _ c) a⁻¹ (inv_pos.mpr ha) hUi
  rw [rescale_inverse _ _ ha.ne'] at hg'
  obtain ⟨g,hg⟩ := hg'
  let P := phaseFlip c true false
  let Q := phaseFlip c false true
  let B : Set (Realization T) := {x | IsVertex x}
  let D : Set (Realization U) := {x | IsVertex x}
  let E := B ∪ f ⁻¹' B ∪ (f.trans P) ⁻¹' D ∪ ((f.trans P).trans g) ⁻¹' D
  have hB : B.Finite := isVertex_finite
  have hD : D.Finite := isVertex_finite
  have hE : E.Finite := ((hB.union (hB.preimage f.injective.injOn)).union
    (hD.preimage (f.trans P).injective.injOn)).union
      (hD.preimage ((f.trans P).trans g).injective.injOn)
  refine ⟨((f.trans P).trans g).trans Q, E, hE, ?_⟩
  intro x hx d hd hxd
  obtain ⟨u,v,hu,hv,hxu,hxv,hF⟩ := hf x (fun z => hx (Or.inl (Or.inl (Or.inl z))))
    (fun z => hx (Or.inl (Or.inl (Or.inr z))))
  obtain ⟨s,t,hs,ht,hxs,hxt,hG⟩ := hg (P (f x)) (fun z => hx (Or.inl (Or.inr z)))
    (fun z => hx (Or.inr z))
  have hP := gridFlip_compatible c true false S hc v s hv hs hxv hxs
  have hQ := gridFlip_compatible c false true S hc t d ht hd hxt hxd
  have hf' := conformal_chart_transition f u v hxu hxv hF
  have hg' := conformal_chart_transition g s t hxs hxt hG
  have h₁ := chart_transition_comp f P u v s hxu hxv hf' hP
  have h₂ := chart_transition_comp (f.trans P) g u s t hxu hxs h₁ hg'
  exact ⟨u,hu,hxu,chart_transition_comp ((f.trans P).trans g) Q u t d hxu hxt h₂ hQ⟩

private theorem grid_chain_of_claim (h : GridRescalingClaim) (S : Finset GridVertex) :
    GridConformalChain PlainGrid ∅ S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact conformalChain_refl _
  | insert c S hc ih =>
    have hs : GridConformalChain PlainGrid S (insert c S) := by
      change GridConformalChain (grid (fun _ => false)) S (insert c S)
      rw [← gridWithFlip_false c]
      exact grid_phase_step h S c hc
    exact conformalChain_trans ih hs

private theorem torusWrap_eq_of_add_shift (k h : ℝ) (hh : h ≠ 0) {u v : ℂ}
    (huv : torusWrap k h hh u = torusWrap k h hh v) (y : ℂ) :
    torusWrap k h hh (y + (v - u)) = torusWrap k h hh y := by
  have he := torusWrap_add k h hh u (v-u)
  rw [show u + (v-u) = v by abel, ← huv] at he
  have hz : torusWrap k h hh (v-u) = 0 := by
    exact add_left_cancel (by simpa only [add_zero] using he.symm)
  rw [torusWrap_add, hz, add_zero]

private theorem torusWrap_lifts_eventually (k h : ℝ) (hh : h ≠ 0) {F G : ℂ → ℂ} {z : ℂ}
    (hF : ContinuousAt F z) (hG : ContinuousAt G z)
    (he : ∀ᶠ w in 𝓝 z, torusWrap k h hh (F w) = torusWrap k h hh (G w)) :
    ∀ᶠ w in 𝓝 z, G w = F w + (G z - F z) := by
  obtain ⟨U,hU,hzU,hI⟩ := (localHomeomorph_torusWrap k h hh).isLocallyInjective (G z)
  have hA : ContinuousAt (fun w => F w + (G z - F z)) z := hF.add continuousAt_const
  have hzA : F z + (G z - F z) ∈ U := by
    rwa [show F z + (G z - F z) = G z by abel]
  have hs := torusWrap_eq_of_add_shift k h hh (he.self_of_nhds)
  filter_upwards [hA.eventually (hU.mem_nhds hzA), hG.eventually (hU.mem_nhds hzU), he]
    with w hw hw' hew
  exact hI hw' hw (hew.symm.trans (hs _).symm)

private theorem locallyConformal_add_const {F : ℂ → ℂ} {z : ℂ}
    (h : LocallyHolomorphicOrAntiholomorphic F z) (a : ℂ) :
    LocallyHolomorphicOrAntiholomorphic (fun w => F w + a) z := by
  rcases h with h | h
  · left
    exact h.mono fun _ hw => hw.add (differentiableAt_const _)
  · right
    refine h.mono fun w hw => ?_
    change DifferentiableAt ℂ (fun v => conj (F v + a)) w
    rw [show (fun v => conj (F v + a)) = (conj ∘ F) + (fun _ => conj a) by
      funext v
      exact map_add conj _ _]
    exact hw.add (differentiableAt_const (conj a))

private theorem grid_chain_impossible (h : ConformalChain (endpointLength false) (endpointLength true)) : False := by
  obtain ⟨f,E,hE,hf⟩ := h
  let H := gridHomeo.symm.trans (f.trans gridHomeo)
  let M := gridHomeo.symm ∘ sourceWrap
  have hm : Continuous M :=
    gridHomeo.symm.continuous.comp (localHomeomorph_torusWrap 0 1 one_ne_zero).continuous
  let V : Set (Realization PlainGrid) := {x | IsVertex x}
  let B := E ∪ V ∪ f ⁻¹' V
  have hV : V.Finite := isVertex_finite
  have hB : B.Finite := (hE.union hV).union (hV.preimage f.injective.injOn)
  apply no_locally_conformal_torus_lift (H := H)
  intro lift hl hLift
  let S := M ⁻¹' B
  have hS : IsClosed S := hB.isClosed.preimage hm
  have hS' : S.Countable := by
    apply (hS.isLindelof).countable_of_isDiscrete
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro z hz
    obtain ⟨U,hU,hzU,hI⟩ := (localHomeomorph_torusWrap 0 1 one_ne_zero).isLocallyInjective z
    let O := U ∩ M ⁻¹' (B \ {M z})ᶜ
    have hO : IsOpen O := hU.inter ((hB.subset Set.sdiff_subset).isClosed.isOpen_compl.preimage hm)
    refine ⟨O,hO,?_⟩
    ext w
    constructor
    · rintro ⟨⟨hwU, hwN⟩, hw⟩
      have hMw : M w = M z := by
        by_contra hn
        exact hwN ⟨hw, Set.notMem_singleton_iff.mpr hn⟩
      exact Set.mem_singleton_iff.mpr (hI hwU hzU (gridHomeo.symm.injective hMw))
    · intro hw
      rcases Set.mem_singleton_iff.mp hw with rfl
      exact ⟨⟨hzU, by simp⟩, hz⟩
  refine ⟨S,hS,hS',?_⟩
  intro z hz
  let x := M z
  have hx : x ∉ E := fun hx => hz (Or.inl (Or.inl hx))
  have hxV : ¬ IsVertex x := fun hx => hz (Or.inl (Or.inr hx))
  have hfxV : ¬ IsVertex (f x) := fun hx => hz (Or.inr hx)
  obtain ⟨a,ha,hxa,haW⟩ := endpoint_chart false x hxV
  obtain ⟨d,hd,hxd,hdW⟩ := endpoint_chart true (f x) hfxV
  obtain ⟨c,hc,hxc,hcd⟩ := hf x hx d hd hxd
  have hac : LocallyHolomorphicOrAntiholomorphic
      (c ∘ (Homeomorph.refl (Realization PlainGrid)) ∘ a.symm) (a x) :=
    sameMetric_compatible a c ha hc hxa hxc
  have had : LocallyHolomorphicOrAntiholomorphic (d ∘ f ∘ a.symm) (a x) := by
    exact chart_transition_comp (Homeomorph.refl _) f a c d hxa hxc hac hcd
  have ha' : ContinuousAt (a ∘ M) z :=
    (a.continuousOn.continuousAt (a.open_source.mem_nhds hxa)).comp hm.continuousAt
  have hsource : ∀ᶠ w in 𝓝 z, sourceWrap (id w) = sourceWrap ((a ∘ M) w) := by
    filter_upwards [hm.continuousAt.eventually (a.open_source.mem_nhds hxa)] with w hw
    change sourceWrap w = sourceWrap (a (M w))
    have h := haW (M w) hw
    change sourceWrap (a (M w)) = gridHomeo (gridHomeo.symm (sourceWrap w)) at h
    rw [h, Homeomorph.apply_symm_apply]
  have hA := torusWrap_lifts_eventually 0 1 one_ne_zero continuousAt_id ha' hsource
  let A (w : ℂ) := w + (a x - z)
  have hAz : A z = a x := by dsimp [A]; abel
  have hAc : Continuous A := continuous_id.add continuous_const
  have hAl : LocallyHolomorphicOrAntiholomorphic A z := by
    left
    exact Filter.Eventually.of_forall fun w => differentiableAt_id.add (differentiableAt_const _)
  have hcomp := locallyConformal_comp hAc.continuousAt hAl (hAz.symm ▸ had)
  let R := d ∘ f ∘ M
  have hfm : ContinuousAt (f ∘ M) z := (f.continuous.comp hm).continuousAt
  have hdAt : ContinuousAt d ((f ∘ M) z) :=
    d.continuousOn.continuousAt (d.open_source.mem_nhds hxd)
  have hR : ContinuousAt R z := hdAt.comp hfm
  have htarget : ∀ᶠ w in 𝓝 z, targetWrap (R w) = targetWrap (lift w) := by
    filter_upwards [(f.continuous.comp hm).continuousAt.eventually (d.open_source.mem_nhds hxd)]
      with w hw
    exact (hdW (f (M w)) hw).trans (congrFun hLift w).symm
  have hD := torusWrap_lifts_eventually (1/8) rhombusHeight rhombusHeight_ne hR hl.continuousAt htarget
  apply locallyConformal_congr _ (locallyConformal_add_const hcomp (lift z - R z))
  filter_upwards [hm.continuousAt.eventually (a.open_source.mem_nhds hxa), hA, hD]
    with w hw hwA hwD
  change d (f (a.symm (A w))) + (lift z - R z) = lift w
  change a (M w) = A w at hwA
  rw [← hwA, a.left_inv hw]
  exact hwD.symm

private theorem gridRescalingClaim_false (h : GridRescalingClaim) : False :=
  grid_chain_impossible (grid_chain_of_claim h Finset.univ)

section Rename

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
variable (e : V ≃ W) (T : Set (Finset V))

private def renameFaces : Set (Finset W) := Finset.map e.toEmbedding '' T

private theorem rename_map_subset_iff {s t : Finset V} :
    s.map e.toEmbedding ⊆ t.map e.toEmbedding ↔ s ⊆ t := by
  simp

private theorem rename_isEdge_map (s : Finset V) :
    ((s.map e.toEmbedding).card = 2 ∧ ∃ t ∈ renameFaces e T, s.map e.toEmbedding ⊆ t) ↔
      (s.card = 2 ∧ ∃ t ∈ T, s ⊆ t) := by
  rw [Finset.card_map]
  constructor
  · rintro ⟨hs, _, ⟨t,ht,rfl⟩, hst⟩
    exact ⟨hs,t,ht,(rename_map_subset_iff e).mp hst⟩
  · rintro ⟨hs,t,ht,hst⟩
    exact ⟨hs,_,⟨t,ht,rfl⟩,(rename_map_subset_iff e).mpr hst⟩

private theorem rename_map_symm (s : Finset W) :
    (s.map e.symm.toEmbedding).map e.toEmbedding = s := by simp [Finset.map_map]

private theorem rename_symm_map (s : Finset V) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by simp [Finset.map_map]

private def renameEdgeBack (s : Edge (renameFaces e T)) : Edge T :=
  ⟨s.val.map e.symm.toEmbedding, (rename_isEdge_map e T _).mp (by
    simpa only [rename_map_symm] using s.property)⟩

private def renameLength (l : Edge T → ℝ) (s : Edge (renameFaces e T)) : ℝ :=
  l (renameEdgeBack e T s)

private theorem rename_coordinates {t : Finset V} {p : V → ℝ} :
    CoordinatesIn (t.map e.toEmbedding) (p ∘ e.symm) ↔ CoordinatesIn t p := by
  constructor
  · intro hp
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · simpa using hp.1 (e i) (by simpa using hi)
    · simpa using hp.2.1 (e i) (by simpa using hi)
    · simpa [Finset.sum_map, Function.comp_apply] using hp.2.2
  · intro hp
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · have h : e.symm i ∈ t := by simpa using hi
      exact hp.1 _ h
    · have h : e.symm i ∉ t := by simpa using hi
      exact hp.2.1 _ h
    · simpa [Finset.sum_map, Function.comp_apply] using hp.2.2

private def renameRealization : Realization T ≃ₜ Realization (renameFaces e T) where
  toFun x := ⟨x.val ∘ e.symm, by
    obtain ⟨t,ht,hx⟩ := x.property
    exact ⟨_, ⟨t,ht,rfl⟩, (rename_coordinates e).mpr hx⟩⟩
  invFun x := ⟨x.val ∘ e, by
    obtain ⟨_,⟨t,ht,rfl⟩,hx⟩ := x.property
    refine ⟨t,ht,(rename_coordinates e).mp ?_⟩
    simpa [Function.comp_def] using hx⟩
  left_inv x := Subtype.ext (funext fun i => by simp)
  right_inv x := Subtype.ext (funext fun i => by simp)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi (fun i => (continuous_apply (e.symm i)).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi (fun i => (continuous_apply (e i)).comp continuous_subtype_val)

private theorem rename_vertex (x : Realization T) :
    IsVertex (renameRealization e T x) ↔ IsVertex x := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨e.symm j,hj⟩
  · rintro ⟨i,hi⟩
    exact ⟨e i, by change x.val (e.symm (e i)) = 1; rwa [Equiv.symm_apply_apply]⟩

private theorem rename_surface [Finite V] (hT : IsSurfaceTriangulation T) :
    IsSurfaceTriangulation (renameFaces e T) := by
  letI : Finite W := Finite.of_equiv V e
  letI : SecondCountableTopology (Realization T) := hT.2.2.1
  refine ⟨?_, fun _ => Set.toFinite _, (renameRealization e T).symm.secondCountableTopology, ?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    simpa using hT.1 t ht
  · intro x
    obtain ⟨c,hc⟩ := hT.2.2.2 ((renameRealization e T).symm x)
    exact ⟨(renameRealization e T).symm.transOpenPartialHomeomorph c,hc⟩

private theorem rename_edgeLength (l : Edge T → ℝ) (i j : V) :
    edgeLength (renameLength e T l) (e i) (e j) = edgeLength l i j := by
  classical
  have he := rename_isEdge_map e T ({i,j} : Finset V)
  have he' : ({i,j} : Finset V).map e.toEmbedding = {e i,e j} := by simp
  rw [he'] at he
  unfold edgeLength
  split
  · rename_i h
    rw [dif_pos (he.mp h)]
    apply congrArg l
    apply Subtype.ext
    change ({e i,e j} : Finset W).map e.symm.toEmbedding = _
    simp
  · rename_i h
    rw [dif_neg (fun h' => h (he.mpr h'))]

private theorem rename_rescale (l : Edge T → ℝ) (v : V) (a : ℝ) :
    rescale (renameLength e T l) (e v) a = renameLength e T (rescale l v a) := by
  funext s
  have h : v ∈ (renameEdgeBack e T s).val ↔ e v ∈ s.val := by
    change v ∈ s.val.map e.symm.toEmbedding ↔ _
    simp
  simp [rescale, renameLength, h]

private theorem rename_discreteMetric {l : Edge T → ℝ} (hl : IsDiscreteMetric l) :
    IsDiscreteMetric (renameLength e T l) := by
  refine ⟨fun s => hl.1 _, ?_⟩
  rintro _ ⟨t,ht,rfl⟩ x hx y hy z hz hxy hyz hxz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hz
  simp only [Function.Embedding.coeFn_mk, Equiv.coe_toEmbedding, rename_edgeLength]
  exact hl.2 t ht i hi j hj k hk (fun h => hxy (congrArg _ h)) (fun h => hyz (congrArg _ h))
    (fun h => hxz (congrArg _ h))

private theorem rename_squaredFaceDist (l : Edge T → ℝ) (t : Finset V) (p q : V → ℝ) :
    squaredFaceDist (renameLength e T l) (t.map e.toEmbedding) (p ∘ e.symm) (q ∘ e.symm) =
      squaredFaceDist l t p q := by
  simp [squaredFaceDist, Finset.sum_map, Function.comp_apply, rename_edgeLength]

private theorem rename_flatChart {l : Edge T → ℝ}
    {d : OpenPartialHomeomorph (Realization (renameFaces e T)) ℂ}
    (hd : IsFlatChart (renameLength e T l) d) :
    IsFlatChart l ((renameRealization e T).transOpenPartialHomeomorph d) := by
  refine ⟨fun x hx hv => hd.1 _ hx ((rename_vertex e T x).mpr hv), ?_⟩
  intro t ht p hp q hq hpt hqt
  change dist (d (renameRealization e T p)) (d (renameRealization e T q)) ^ 2 = _
  have hdist := hd.2 _ ⟨t,ht,rfl⟩ _ hp _ hq ((rename_coordinates e).mpr hpt)
    ((rename_coordinates e).mpr hqt)
  exact hdist.trans (rename_squaredFaceDist e T l t p.val q.val)

private theorem rename_conformallyEquivalent {l m : Edge T → ℝ}
    (h : ConformallyEquivalent (renameLength e T l) (renameLength e T m)) :
    ConformallyEquivalent l m := by
  obtain ⟨f,hf⟩ := h
  let g := renameRealization e T
  refine ⟨g.trans (f.trans g.symm), ?_⟩
  intro x hx hx'
  have heq : g (g.symm (f (g x))) = f (g x) := g.apply_symm_apply _
  have hv : ¬ IsVertex (f (g x)) := by
    rw [← heq]
    exact fun h => hx' ((rename_vertex e T _).mp h)
  obtain ⟨c,d,hc,hd,hxc,hxd,hcd⟩ := hf (g x) (fun h => hx ((rename_vertex e T x).mp h)) hv
  refine ⟨g.transOpenPartialHomeomorph c, g.transOpenPartialHomeomorph d,
    rename_flatChart e T hc, rename_flatChart e T hd, hxc, ?_, ?_⟩
  · change g (g.symm (f (g x))) ∈ d.source
    rwa [heq]
  · have hfun :
        g.transOpenPartialHomeomorph d ∘ g.trans (f.trans g.symm) ∘
            (g.transOpenPartialHomeomorph c).symm = d ∘ f ∘ c.symm := by
      funext z
      change d (g (g.symm (f (g (g.symm (c.symm z)))))) = d (f (c.symm z))
      rw [g.apply_symm_apply, g.apply_symm_apply]
    rw [hfun]
    convert hcd using 1
    ext z
    change (z ∈ c.target ∧ g (g.symm (f (g (g.symm (c.symm z))))) ∈ d.source) ↔
      (z ∈ c.target ∧ f (c.symm z) ∈ d.source)
    rw [g.apply_symm_apply, g.apply_symm_apply]

end Rename

/-- Transport the finite grid to the vertex universe of the pinned statement. -/
private theorem rescaling_claim_universe (h : type_of% @OMA.S_mo_412611.main) : GridRescalingClaim := by
  classical
  intro T hT l hl v hv a ha hm
  let e : GridVertex ≃ ULift GridVertex := Equiv.ulift.symm
  have hv' : ∃ t ∈ renameFaces e T, e v ∈ t := by
    obtain ⟨t,ht,hv⟩ := hv
    exact ⟨_,⟨t,ht,rfl⟩,Finset.mem_map.mpr ⟨v,hv,rfl⟩⟩
  have h' := h (renameFaces e T) (rename_surface e T hT) (renameLength e T l)
    (rename_discreteMetric e T hl) (e v) hv' a ha
  rw [rename_rescale e T l v a] at h'
  exact rename_conformallyEquivalent e T (h' (rename_discreteMetric e T hm))

end OMA.Mo412611

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412611.main) :=
  fun h => OMA.Mo412611.gridRescalingClaim_false (OMA.Mo412611.rescaling_claim_universe h)
