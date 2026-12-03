import OMAStatements.S_oeis_a357888

-- Credit: @Venkat-RJ

/-! A unimodular frame for any four or more directions in a parent-closed
Farey family, in the coordinates used in Simpson's minimum-area polygon theorem. -/

namespace OMA.R_oeis_a357888_R1
open OMA.S_oeis_a357888 Finset

private abbrev V := ℤ × ℤ

private def U : V := (0, 1)
private def W : V := (1, 1)

private def mediantNode (u w : V) (path : List Bool) : V :=
  let b := path.foldl (fun (x : V × V) r => if r then (x.1+x.2, x.2) else (x.1,x.1+x.2)) (u,w)
  b.1 + b.2

private def directions (S : Finset (List Bool)) : Finset V :=
  {U, W} ∪ S.image (mediantNode U W)

private def signed (D : Finset V) : Finset V := D ∪ D.image Neg.neg

private def leftFrame (v : V) : V := (v.1, v.2 - 2*v.1)
private def rightFrame (v : V) : V := (2*v.1 - v.2, v.2 - v.1)

private def unitDirs : Finset V := {(1,0), (-1,0), (0,1), (0,-1)}
private def diagonalDirs : Finset V := {(1,1), (-1,-1), (1,-1), (-1,1)}

private theorem first_nodes (S : Finset (List Bool)) (hsize : 2 ≤ S.card)
    (hclosed : ∀ p ∈ S, ∀ a b, p = a ++ b → a ∈ S) :
    [] ∈ S ∧ ([false] ∈ S ∨ [true] ∈ S) := by
  have hnon : ¬ S ⊆ {[]} := by
    intro h
    have := card_le_card h
    simp at this
    omega
  obtain ⟨p, hp, hpos⟩ := not_subset.mp hnon
  cases p with
  | nil => simp at hpos
  | cons z l =>
    refine ⟨hclosed _ hp [] (z :: l) rfl, ?_⟩
    have := hclosed _ hp [z] l rfl
    cases z <;> simp_all

private def leftCore : Finset V := {U, W, mediantNode U W [], mediantNode U W [false]}
private def rightCore : Finset V := {U, W, mediantNode U W [], mediantNode U W [true]}

private theorem signed_mono {A B : Finset V} (h : A ⊆ B) : signed A ⊆ signed B :=
  union_subset_union h (image_subset_image h)

/-- A set with at least four Farey directions (including the two endpoints) and
all parent directions contains the four unit and four diagonal vectors up to an
orientation-preserving integer change of coordinates and signs. -/
theorem farey_frame (S : Finset (List Bool)) (hsize : 2 ≤ S.card)
    (hclosed : ∀ p ∈ S, ∀ a b, p = a ++ b → a ∈ S) :
    ∃ F : V → V, (F = leftFrame ∨ F = rightFrame) ∧
      unitDirs ∪ diagonalDirs ⊆ (signed (directions S)).image F := by
  obtain ⟨h0,h1⟩ := first_nodes S hsize hclosed
  have hu : U ∈ directions S := by simp [directions]
  have hw : W ∈ directions S := by simp [directions]
  have hn {p} (hp : p ∈ S) : mediantNode U W p ∈ directions S :=
    mem_union_right _ (mem_image_of_mem _ hp)
  rcases h1 with hl | hr
  · refine ⟨leftFrame, Or.inl rfl, ?_⟩
    have hsub : leftCore ⊆ directions S := by
      intro x hx
      simp only [leftCore, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hu
      · exact hw
      · exact hn h0
      · exact hn hl
    exact (show unitDirs ∪ diagonalDirs ⊆ (signed leftCore).image leftFrame by decide).trans
      (image_subset_image (signed_mono hsub))
  · refine ⟨rightFrame, Or.inr rfl, ?_⟩
    have hsub : rightCore ⊆ directions S := by
      intro x hx
      simp only [rightCore, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hu
      · exact hw
      · exact hn h0
      · exact hn hr
    exact (show unitDirs ∪ diagonalDirs ⊆ (signed rightCore).image rightFrame by decide).trans
      (image_subset_image (signed_mono hsub))

private theorem frame_cross {F : V → V} (hf : F = leftFrame ∨ F = rightFrame) (u v : V) :
    cross (F u) (F v) = cross u v := by rcases hf with rfl|rfl <;> simp [cross,leftFrame,rightFrame] <;> ring

private theorem frame_sub {F : V → V} (hf : F = leftFrame ∨ F = rightFrame) (u v : V) :
    F u - F v = F (u-v) := by rcases hf with rfl|rfl <;> ext <;> simp [leftFrame,rightFrame] <;> ring

/-- Both frames used in `farey_frame` preserve the exact convexity and area
from the official statement, for any vertex sequence. -/
theorem preserves_polygon {F : V → V} (hf : F = leftFrame ∨ F = rightFrame)
    {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p) :
    IsConvexGon n (F ∘ p) ∧ area2 n (F ∘ p) = area2 n p := by
  refine ⟨⟨hp.1, fun j => congrArg F (hp.2.1 j), ?_⟩, ?_⟩
  · intro i j hi hj hne hne'
    simpa only [Function.comp_apply, frame_sub hf, frame_cross hf] using hp.2.2 i j hi hj hne hne'
  · simp only [area2, Function.comp_apply, frame_cross hf]

private def edges (n : ℕ) (p : ℕ → V) : Finset V :=
  (range n).image fun i => p (i+1) - p i

private theorem side_cross {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    0 ≤ cross (p (i+1) - p i) (p j - p i) := by
  by_cases he : j = i
  · subst j; simp [cross]
  by_cases hn : j = (i+1) % n
  · rw [hn, hp.2.1.map_mod_nat]; simp [cross, mul_comm]
  exact (hp.2.2 i j hi hj he hn).le

private theorem edge_inj {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p) :
    Set.InjOn (fun i : ℕ => p (i+1) - p i) (range n : Finset ℕ) := by
  intro i hi j hj he
  simp only [coe_range, Set.mem_Iio] at hi hj
  by_contra hij
  have c1 := side_cross hp hi hj
  have c2 := side_cross hp hj hi
  change p (i+1) - p i = p (j+1) - p j at he
  rw [← he] at c2
  have eqcross : cross (p (i+1) - p i) (p j - p i) =
      -cross (p (i+1) - p i) (p i - p j) := by simp [cross]; ring
  have hnext : j = (i+1) % n := by
    by_contra hn
    have := hp.2.2 i j hi hj (Ne.symm hij) hn
    omega
  have hprev : i = (j+1) % n := by
    by_contra hn
    have h := hp.2.2 j i hj hi hij hn
    rw [← he] at h
    omega
  have h3 := hp.1
  have next_eq (a : ℕ) (ha : a < n) : (a+1)%n = if a+1<n then a+1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show a+1=n by omega, Nat.mod_self]
  rw [next_eq i hi] at hnext
  rw [next_eq j hj] at hprev
  split_ifs at hnext hprev <;> omega

private theorem small_vector {v : V} :
    (sqLen v = 1 ↔ v ∈ unitDirs) ∧ (sqLen v = 2 ↔ v ∈ diagonalDirs) := by
  obtain ⟨x,y⟩ := v
  have one (h : x ^ 2 + y ^ 2 ≤ 2) : (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) := by
    constructor <;> constructor <;> nlinarith [sq_nonneg (x+1),sq_nonneg (x-1),sq_nonneg (y+1),sq_nonneg (y-1),sq_nonneg x,sq_nonneg y]
  by_cases h : x ^ 2 + y ^ 2 ≤ 2
  · obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := one h
    interval_cases x <;> interval_cases y <;> decide
  · have hu : (x,y) ∉ unitDirs := by
      intro hmem
      simp only [unitDirs, mem_insert, mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at h
    have hd : (x,y) ∉ diagonalDirs := by
      intro hmem
      simp only [diagonalDirs, mem_insert, mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at h
    simp only [hu,hd,sqLen,iff_false]
    omega

theorem exact_counts {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p)
    (he : unitDirs ∪ diagonalDirs ⊆ edges n p) :
    numSides n p 1 = 4 ∧ numSides n p 2 = 4 := by
  classical
  have count (s : ℤ) (D : Finset V) (characterize : ∀ v, sqLen v = s ↔ v ∈ D)
      (included : D ⊆ edges n p) : numSides n p s = D.card := by
    let f := fun i : ℕ => p (i+1) - p i
    let K := (range n).filter fun i => sqLen (f i) = s
    have h : K.image f = D := by
      ext v; constructor
      · intro hv
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        exact (characterize _).mp (mem_filter.mp hi).2
      · intro hv
        obtain ⟨i,hi,rfl⟩ := mem_image.mp (included hv)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(characterize _).mpr hv⟩,rfl⟩
    change K.card = D.card
    rw [←h]; symm; apply card_image_of_injOn
    exact (edge_inj hp).mono (fun _ hx => (mem_filter.mp hx).1)
  exact ⟨(count 1 unitDirs (fun v => (small_vector (v:=v)).1) (fun _ h => he (mem_union_left _ h))).trans (by decide),
    (count 2 diagonalDirs (fun v => (small_vector (v:=v)).2) (fun _ h => he (mem_union_right _ h))).trans (by decide)⟩

theorem normalized_minimizer {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p)
    (hmin : ∀ q, IsConvexGon n q → area2 n p ≤ area2 n q)
    (S : Finset (List Bool)) (hsize : 2 ≤ S.card)
    (hclosed : ∀ q ∈ S, ∀ a b, q = a ++ b → a ∈ S)
    (hedges : signed (directions S) ⊆ edges n p) :
    ∃ q : ℕ → V, IsConvexGon n q ∧
      (∀ r, IsConvexGon n r → area2 n q ≤ area2 n r) ∧
      numSides n q 1 = 4 ∧ numSides n q 2 = 4 := by
  obtain ⟨F,hF,hdirs⟩ := farey_frame S hsize hclosed
  obtain ⟨hq,ha⟩ := preserves_polygon hF hp
  refine ⟨F ∘ p,hq,fun r hr => ha ▸ hmin r hr,exact_counts hq ?_⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (hdirs hv)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hedges hu)
  exact mem_image.mpr ⟨i,hi,frame_sub hF _ _⟩

/-- Simpson, *Convex lattice polygons of minimum area* (1990), Theorems 2 and 9.
A centrally symmetric optimizer has a half-set of edge directions closed
under Farey parents. The prefix condition records descent towards the root of
the mediant tree starting at `(0,1)` and `(1,1)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → Even n → ∃ p : ℕ → ℤ × ℤ, IsConvexGon n p ∧
    (∀ q, IsConvexGon n q → area2 n p ≤ area2 n q) ∧
    ∃ S : Finset (List Bool), 2 ≤ S.card ∧
      (∀ q ∈ S, ∀ a b, q = a ++ b → a ∈ S) ∧
    let D := ({(0,1), (1,1)} : Finset (ℤ × ℤ)) ∪ S.image (fun path =>
      let b := path.foldl (fun (x : (ℤ × ℤ) × (ℤ × ℤ)) r =>
        if r then (x.1+x.2,x.2) else (x.1,x.1+x.2)) ((0,1),(1,1))
      b.1+b.2)
    D ∪ D.image Neg.neg ⊆ (Finset.range n).image (fun i => p (i+1) - p i)

/-- The remaining minimum-area lattice polygons have an odd number of vertices. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → Odd n → ∃ p : ℕ → ℤ × ℤ, IsConvexGon n p ∧
    (∀ q, IsConvexGon n q → area2 n p ≤ area2 n q) ∧
    numSides n p 1 = 4 ∧ (12 ≤ n → numSides n p 2 = 4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357888.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨p, hp, hm, S, hs, hc, hd⟩ := he n hn h
    obtain ⟨q, hq, hmin, h1, h2⟩ := normalized_minimizer hp hm S hs hc hd
    exact ⟨q, hq, hmin, h1, fun _ => h2⟩
  · exact ho n hn h

end OMA.R_oeis_a357888_R1
