import OMAStatements.S_mo_469655

/-
Copyright (c) 2019 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn
-/
/-
Adapted from Mathlib Archive/Wiedijk100Theorems/CubingACube.lean.
-/

open Real Set Function Fin

namespace OMA.CubeDissection

noncomputable section

variable {n : ℕ}

/-- Given three intervals `I, J, K` such that `J ⊂ I`,
  neither endpoint of `J` coincides with an endpoint of `I`, `¬ (K ⊆ J)` and
  `K` does not lie completely to the left nor completely to the right of `J`.
  Then `I ∩ K \ J` is nonempty. -/
theorem q0 {α} [LinearOrder α] {x₁ x₂ y₁ y₂ z₁ z₂ w : α} (h₁ : x₁ < y₁) (hy : y₁ < y₂)
    (h₂ : y₂ < x₂) (hz₁ : z₁ ≤ y₂) (hz₂ : y₁ ≤ z₂) (hw : w ∉ Ico y₁ y₂ ∧ w ∈ Ico z₁ z₂) :
    ∃ w, w ∈ Ico x₁ x₂ ∧ w ∉ Ico y₁ y₂ ∧ w ∈ Ico z₁ z₂ := by
  simp only [not_and, not_lt, mem_Ico] at hw
  refine ⟨max x₁ (min w y₂), ?_, ?_, ?_⟩
  · simp [lt_trans h₁ (lt_trans hy h₂), h₂]
  · simp +contextual [hw, not_le_of_gt h₁]
  · simp [hw.2.1, hw.2.2, hz₁, lt_of_lt_of_le h₁ hz₂]

/-- A (hyper)-cube (in standard orientation) is a vector `b` consisting of the q12-left point
of the cube, a width `w` and a proof that `w > 0`. We use functions from `Fin n` to denote vectors.
-/
structure Cube (n : ℕ) : Type where
  b : Fin n → ℝ -- q12-left coordinate
  w : ℝ -- width
  hw : 0 < w

namespace Cube

theorem q1 (c : Cube n) : 0 ≤ c.w :=
  le_of_lt c.hw

/-- The j-th q2 of a cube is the half-open interval `[b j, b j + w)` -/
def q2 (c : Cube n) (j : Fin n) : Set ℝ :=
  Ico (c.b j) (c.b j + c.w)

@[simp]
theorem q3 (c : Cube n) (j : Fin n) : c.b j ∈ c.q2 j := by simp [q2, Cube.hw]

def q4 (c : Cube n) : Set (Fin n → ℝ) :=
  {x | ∀ j, x j ∈ q2 c j}

theorem q5 (c : Cube n) (i : Fin n) : (q2 c i).Nonempty := by simp [q2, c.hw]

theorem q6 (c : Cube n) : pi univ (q2 c) = c.q4 :=
  ext fun _ => mem_univ_pi

theorem q7 {c c' : Cube n} : c.q4 ⊆ c'.q4 ↔ ∀ j, c.q2 j ⊆ c'.q2 j := by
  simp only [← q6, univ_pi_subset_univ_pi_iff, (c.q5 _).ne_empty, exists_false,
    or_false]

theorem q8 {c c' : Cube n} :
    Disjoint c.q4 c'.q4 ↔ ∃ j, Disjoint (c.q2 j) (c'.q2 j) := by
  simp only [← q6, disjoint_univ_pi]

theorem q9 (c : Cube n) : c.b ∈ c.q4 := by simp [q4]

protected def tail (c : Cube (n + 1)) : Cube n :=
  ⟨tail c.b, c.w, c.hw⟩

theorem q11 (c : Cube (n + 1)) (j : Fin n) : c.tail.q2 j = c.q2 j.succ :=
  rfl

def q12 (c : Cube (n + 1)) : Set (Fin (n + 1) → ℝ) :=
  {x | x 0 = c.b 0 ∧ tail x ∈ c.tail.q4}

theorem q13 (c : Cube (n + 1)) : c.b ∈ c.q12 := by
  simp [q12, q4, q2, Cube.hw, Cube.tail]

def q14 (c : Cube (n + 1)) : ℝ :=
  c.b 0 + c.w

theorem q15 (c : Cube (n + 1)) : c.b 0 < c.q14 := by simp [q14, hw]

theorem q16 (c : Cube (n + 1)) : c.b 0 ≠ c.q14 :=
  ne_of_lt c.q15

def q17 (c : Cube (n + 1)) : Cube (n + 1) :=
  ⟨cons c.q14 <| tail c.b, c.w, c.hw⟩

@[simp]
theorem q18 (c : Cube (n + 1)) : c.q17.tail = c.tail := by simp [q17, Cube.tail]

@[simp]
theorem q19 (c : Cube (n + 1)) : c.q17.b 0 = c.q14 :=
  rfl

def q20 : Cube n :=
  ⟨fun _ => 0, 1, by simp⟩

@[simp]
theorem q21 {j : Fin n} : q20.q2 j = Ico 0 1 := by
  norm_num [q20, q2]

end Cube

open Cube

variable {ι : Type} {cs : ι → Cube (n + 1)} {i i' : ι}

/-- A finite dissection with distinct widths among the cubes based at each height. -/
structure Correct (cs : ι → Cube (n + 1)) : Prop where
  PairwiseDisjoint : Pairwise (Disjoint on Cube.q4 ∘ cs)
  iUnion_eq : ⋃ i : ι, (cs i).q4 = q20.q4
  distinctAtHeight : ∀ ⦃i j : ι⦄, (cs i).b 0 = (cs j).b 0 → (cs i).w = (cs j).w → i = j
  three_le : 3 ≤ n + 1

namespace Correct

variable (h : Correct cs)
include h

theorem q22 {i} : (cs i).q4 ⊆ q20.q4 := by
  convert! h.iUnion_eq ▸ subset_iUnion _ i

theorem q23 {i j} : (cs i).q2 j ⊆ Ico 0 1 := by
  simpa only [q21] using q7.1 h.q22 j

theorem q24 {i j x} (hx : x ∈ (cs i).q2 j) : 0 ≤ x :=
  (q23 h hx).1

theorem q25 {i p} (hp : p ∈ (cs i).q4) (j) : 0 ≤ p j :=
  q24 h (hp j)

theorem q26 {i j} : 0 ≤ (cs i).b j :=
  q25 h (cs i).q9 j

theorem q27 {j} : (cs i).b j + (cs i).w ≤ 1 := by
  have : q2 (cs i) j ⊆ Ico 0 1 := q23 h
  rw [q2, Ico_subset_Ico_iff] at this
  · convert! this.2
  · simp [hw]

theorem q28 : Nontrivial (Fin n) :=
  Fin.nontrivial_iff_two_le.2 (Nat.le_of_succ_le_succ h.three_le)

/-- The width of any cube in the partition cannot be 1. -/
theorem q29 [Nontrivial ι] (i : ι) : (cs i).w ≠ 1 := by
  intro hi
  obtain ⟨i', hi'⟩ := exists_ne i
  let p := (cs i').b
  have hp : p ∈ (cs i').q4 := (cs i').q9
  have h2p : p ∈ (cs i).q4 := by
    intro j; constructor
    · trans (0 : ℝ)
      · rw [← add_le_add_iff_right (1 : ℝ)]; convert! q27 h
        · rw [hi]
        · rw [zero_add]
      · apply q26 h
    · apply lt_of_lt_of_le (q23 h <| (cs i').q3 j).2
      simp [hi, q26 h]
  exact (h.PairwiseDisjoint hi').le_bot ⟨hp, h2p⟩

/-- The top of a cube (which is the q12 of the cube shifted up by its width) must be covered by
  bottoms of (other) cubes in the family. -/
theorem q30 (hc : (cs i).q14 ≠ 1) :
    (cs i).q17.q12 ⊆ ⋃ i : ι, (cs i).q12 := by
  intro p hp; obtain ⟨hp0, hps⟩ := hp; rw [q18] at hps
  have : p ∈ (q20 : Cube (n + 1)).q4 := by
    simp only [q4, forall_iff_succ, hp0, q21, mem_ofPred_eq, mem_Ico, q19]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← zero_add (0 : ℝ)]; apply add_le_add
      · apply q26 h
      · apply (cs i).q1
    · exact lt_of_le_of_ne (q27 h) hc
    intro j; exact q23 h (hps j)
  rw [← h.iUnion_eq, mem_iUnion] at this; rcases this with ⟨i', hi'⟩
  rw [mem_iUnion]; use i'; refine ⟨?_, fun j => hi' j.succ⟩
  have : i ≠ i' := by rintro rfl; apply not_le_of_gt (hi' 0).2; rw [hp0]; rfl
  have := h.PairwiseDisjoint this
  rw [onFun, comp_apply, comp_apply, q8, exists_fin_succ] at this
  rcases this with (h0 | ⟨j, hj⟩)
  · rw [hp0]; symm; apply eq_of_Ico_disjoint h0 (by simp [hw]) _
    convert! hi' 0; rw [hp0]; rfl
  · exfalso; apply not_disjoint_iff.mpr ⟨tail p j, hps j, hi' j.succ⟩ hj

end Correct

/-- A valley is a square on which cubes in the family of cubes are placed, so that the cubes
  completely cover the valley and none of those cubes is partially outside the square.
  We also require that no cube on it has the same size as the valley (so that there are at least
  two cubes on the valley).
  This is the main concept in the formalization.
  We prove that the smallest cube on a valley has another valley on the top of it, which
  gives an infinite sequence of cubes in the partition, which contradicts the finiteness.
  A valley is characterized by a cube `c` (which is not a cube in the family `cs`) by considering
  the q12 face of `c`. -/
def q31 (cs : ι → Cube (n + 1)) (c : Cube (n + 1)) : Prop :=
  (c.q12 ⊆ ⋃ i : ι, (cs i).q12) ∧
  (∀ i, (cs i).b 0 = c.b 0 →
    (∃ x, x ∈ (cs i).tail.q4 ∩ c.tail.q4) → (cs i).tail.q4 ⊆ c.tail.q4) ∧
  ∀ i : ι, (cs i).b 0 = c.b 0 → (cs i).tail.q4 ⊆ c.tail.q4 → (cs i).w ≠ c.w

variable {c : Cube (n + 1)} (h : Correct cs) (v : q31 cs c)

/-- The q12 of the unit cube is a valley -/
theorem q32 [Nontrivial ι] (h : Correct cs) : q31 cs q20 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp only [q12, and_imp, mem_iUnion, mem_ofPred_eq]
    intro h0 hv
    have : v ∈ (q20 : Cube (n + 1)).q4 := by
      dsimp only [q4, q20, mem_ofPred_eq]
      rw [forall_iff_succ, h0]; constructor
      · norm_num [q2, q20]
      · exact hv
    rw [← h.iUnion_eq, mem_iUnion] at this; rcases this with ⟨i, hi⟩
    use i
    constructor
    · apply le_antisymm
      · rw [h0]; exact h.q26
      · exact (hi 0).1
    intro j; exact hi _
  · intro i _ _; rw [q7]; intro j; convert! h.q23 using 1; simp [q11]
  · intro i _ _; exact h.q29 i

/-- the cubes which lie in the valley `c` -/
def q33 (cs : ι → Cube (n + 1)) (c : Cube (n + 1)) : Set ι :=
  {i : ι | (cs i).b 0 = c.b 0 ∧ (cs i).tail.q4 ⊆ c.tail.q4}

/-- A cube which lies on the boundary of a valley in dimension `j` -/
def q34 (_ : i ∈ q33 cs c) (j : Fin n) : Prop :=
  c.b j.succ = (cs i).b j.succ ∨ (cs i).b j.succ + (cs i).w = c.b j.succ + c.w

theorem q35 (hi : i ∈ q33 cs c) : ∀ j, (cs i).tail.q2 j ⊆ c.tail.q2 j := by
  rw [← q7]; exact hi.2

theorem q36 (hi : i ∈ q33 cs c) : c.b 0 ∈ (cs i).q2 0 := by
  convert! q3 (cs i) _ using 1; rw [hi.1]

theorem q37 (hi : i ∈ q33 cs c) (j : Fin n) : c.b j.succ ≤ (cs i).b j.succ :=
  (q35 hi j <| q3 _ _).1

theorem q38 (hi : i ∈ q33 cs c) (j : Fin n) :
    (cs i).b j.succ + (cs i).w ≤ c.b j.succ + c.w := by
  have h' := q35 hi j; dsimp only [q2] at h'; rw [Ico_subset_Ico_iff] at h'
  · exact h'.2
  · simp [hw]

section
include h v

/-- Every cube in the valley must be smaller than it -/
theorem q39 (hi : i ∈ q33 cs c) : (cs i).w < c.w := by
  apply lt_of_le_of_ne _ (v.2.2 i hi.1 hi.2)
  have j : Fin n := ⟨1, Nat.le_of_succ_le_succ h.three_le⟩
  rw [← add_le_add_iff_left ((cs i).b j.succ)]
  apply le_trans (q38 hi j); gcongr; apply q37 hi

/-- There are at least two cubes in a valley -/
theorem q40 : (q33 cs c).Nontrivial := by
  rcases v.1 c.q13 with ⟨_, ⟨i, rfl⟩, hi⟩
  have h2i : i ∈ q33 cs c :=
    ⟨hi.1.symm, v.2.1 i hi.1.symm ⟨tail c.b, hi.2, fun j => c.q3 j.succ⟩⟩
  let j : Fin (n + 1) := ⟨2, h.three_le⟩
  have hj : 0 ≠ j := by simp only [j, Fin.ext_iff, Ne]; norm_num
  let p : Fin (n + 1) → ℝ := fun j' => if j' = j then c.b j + (cs i).w else c.b j'
  have hp : p ∈ c.q12 := by
    constructor
    · simp only [p, if_neg hj]
    intro j'; simp only [tail, q11]
    by_cases hj' : j'.succ = j
    · simp [p, if_pos, q2, hj', q1, q39 h v h2i]
    · simp [p, if_neg hj']
  rcases v.1 hp with ⟨_, ⟨i', rfl⟩, hi'⟩
  have h2i' : i' ∈ q33 cs c := ⟨hi'.1.symm, v.2.1 i' hi'.1.symm ⟨tail p, hi'.2, hp.2⟩⟩
  refine ⟨i, h2i, i', h2i', ?_⟩
  rintro rfl
  apply not_le_of_gt (hi'.2 ⟨1, Nat.le_of_succ_le_succ h.three_le⟩).2
  simp only [tail, Cube.tail, p]
  rw [if_pos]
  · gcongr
    exact (hi.2 _).1
  simp [j]

/-- There is a cube in the valley -/
theorem q41 : (q33 cs c).Nonempty :=
  (q40 h v).nonempty

variable [Finite ι]

/-- There is a smallest cube in the valley -/
theorem q42 : ∃ i ∈ q33 cs c, ∀ i' ∈ q33 cs c, (cs i).w ≤ (cs i').w :=
  (q33 cs c).exists_min_image (fun i => (cs i).w) (Set.toFinite _) (q41 h v)

/-- We let `q43` be the (index for the) smallest cube in the valley `c` -/
def q43 : ι :=
  Classical.choose <| q42 h v

variable {h v}

theorem q44 : q43 h v ∈ q33 cs c :=
  (Classical.choose_spec <| q42 h v).1

theorem q45 (hi : i ∈ q33 cs c) : (cs <| q43 h v).w ≤ (cs i).w :=
  (Classical.choose_spec <| q42 h v).2 i hi

theorem q46 (hii' : q43 h v ≠ i) (hi : i ∈ q33 cs c) :
    (cs <| q43 h v).w < (cs i).w :=
  (q45 hi).lt_of_ne fun hw => hii' (h.distinctAtHeight
    (q44.1.trans hi.1.symm) hw)

/-- The top of `q43` cannot be 1, since there is a larger cube in the valley -/
theorem q47 : (cs <| q43 h v).q14 ≠ 1 := by
  apply ne_of_lt; rcases (q40 h v).exists_ne (q43 h v) with ⟨i, hi, h2i⟩
  apply lt_of_lt_of_le _ h.q27
  · exact i
  · exact 0
  rw [q14, q44.1, hi.1, add_lt_add_iff_left]
  exact q46 h2i.symm hi

/-- If `q43` lies on the boundary of the valley in dimension j, then this lemma expresses that all
  other cubes on the same boundary extend further from the boundary.
  More precisely, there is a j-th coordinate `x : ℝ` in the valley, but not in `q43`,
  such that every cube that shares a (particular) j-th coordinate with `q43` also contains j-th
  coordinate `x` -/
theorem q48 {j} (bi : q34 (q44 : q43 h v ∈ _) j) :
    ∃ x : ℝ, x ∈ c.q2 j.succ \ (cs <| q43 h v).q2 j.succ ∧
      ∀ ⦃i'⦄ (_ : i' ∈ q33 cs c),
        i' ≠ q43 h v → (cs <| q43 h v).b j.succ ∈ (cs i').q2 j.succ → x ∈ (cs i').q2 j.succ := by
  let i := q43 h v; have hi : i ∈ q33 cs c := q44
  obtain bi | bi := bi
  · refine ⟨(cs i).b j.succ + (cs i).w, ⟨?_, ?_⟩, ?_⟩
    · simp [i, q2, bi, q1, q39 h v hi]
    · intro h'; simpa [i, lt_irrefl] using h'.2
    intro i' hi' i'_i h2i'; constructor
    · apply le_trans h2i'.1
      simp [i, q1]
    apply lt_of_lt_of_le (add_lt_add_right (q46 i'_i.symm hi') _)
    simp [i, bi.symm, q37 hi']
  let s := q33 cs c \ {i}
  have hs : s.Nonempty := by
    rcases (q40 h v).exists_ne i with ⟨i', hi', h2i'⟩
    exact ⟨i', hi', h2i'⟩
  rcases Set.exists_min_image s (w <| cs ·) (Set.toFinite _) hs with ⟨i', ⟨hi', h2i'⟩, h3i'⟩
  rw [mem_singleton_iff] at h2i'
  let x := c.b j.succ + c.w - (cs i').w
  have hx : x < (cs i).b j.succ := by
    dsimp only [x]; rw [← bi, add_sub_assoc, add_lt_iff_neg_left, sub_lt_zero]
    apply q46 (Ne.symm h2i') hi'
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · simp only [q2, neg_lt_zero, hw, add_lt_iff_neg_left, and_true, mem_Ico, sub_eq_add_neg, x]
    rw [add_assoc, le_add_iff_nonneg_right, ← sub_eq_add_neg, sub_nonneg]
    apply le_of_lt (q39 h v hi')
  · simp only [q2, not_and_or, not_lt, not_le, mem_Ico]; left; exact hx
  intro i'' hi'' h2i'' h3i''; constructor; swap; · apply lt_trans hx h3i''.2
  rw [le_sub_iff_add_le]
  grw [← q38 hi'', h3i' i'' ⟨hi'', h2i''⟩]

variable (h v)

/-- `q43` cannot lie on the boundary of the valley. Otherwise, the cube adjacent to it in the `j`-th
  direction will intersect one of the neighbouring cubes on the same boundary as `q43`. -/
theorem q49 (j : Fin n) : ¬q34 (q44 : q43 h v ∈ _) j := by
  let i := q43 h v; have hi : i ∈ q33 cs c := q44
  have := h.q28
  rcases exists_ne j with ⟨j', hj'⟩
  intro hj
  rcases q48 hj with ⟨x, ⟨hx, h2x⟩, h3x⟩
  let p : Fin (n + 1) → ℝ := cons (c.b 0) fun j₂ => if j₂ = j then x else (cs i).b j₂.succ
  have hp : p ∈ c.q12 := by
    suffices ∀ j' : Fin n, ite (j' = j) x ((cs i).b j'.succ) ∈ c.q2 j'.succ by
      simpa [p, q12, q4, tail, q11]
    intro j₂
    by_cases hj₂ : j₂ = j
    · simp [hj₂, hx]
    simp only [hj₂, ite_false]; apply q35 hi; apply q3
  rcases v.1 hp with ⟨_, ⟨i', rfl⟩, hi'⟩
  have h2i' : i' ∈ q33 cs c := ⟨hi'.1.symm, v.2.1 i' hi'.1.symm ⟨tail p, hi'.2, hp.2⟩⟩
  have i_i' : i ≠ i' := by rintro rfl; simpa [i, p, q11, h2x] using hi'.2 j
  have : Nonempty (↥((cs i').tail.q2 j' \ (cs i).tail.q2 j')) := by
    apply nonempty_Ico_sdiff
    · apply q46 i_i' h2i'
    · apply hw
  rcases this with ⟨⟨x', hx'⟩⟩
  let p' : Fin (n + 1) → ℝ := cons (c.b 0) fun j₂ => if j₂ = j' then x' else (cs i).b j₂.succ
  have hp' : p' ∈ c.q12 := by
    suffices ∀ j : Fin n, ite (j = j') x' ((cs i).b j.succ) ∈ c.q2 j.succ by
      simpa [p', q12, q4, tail, q11]
    intro j₂
    by_cases hj₂ : j₂ = j'; · simpa [hj₂] using! q35 h2i' _ hx'.1
    simp only [ite_false, hj₂]; apply q35 hi; apply q3
  rcases v.1 hp' with ⟨_, ⟨i'', rfl⟩, hi''⟩
  have h2i'' : i'' ∈ q33 cs c := ⟨hi''.1.symm, v.2.1 i'' hi''.1.symm ⟨tail p', hi''.2, hp'.2⟩⟩
  have i'_i'' : i' ≠ i'' := by
    rintro ⟨⟩
    have : (cs i).b ∈ (cs i').q4 := by
      simp only [q4, forall_iff_succ, hi.1, q36 h2i', true_and, mem_ofPred_eq]
      intro j₂; by_cases hj₂ : j₂ = j
      · simpa [p', q11, hj'.symm, hj₂] using hi''.2 j
      · simpa [p, hj₂] using! hi'.2 j₂
    apply not_disjoint_iff.mpr ⟨(cs i).b, (cs i).q9, this⟩ (h.PairwiseDisjoint i_i')
  have i_i'' : i ≠ i'' := by intro h; induction h; simpa [p', hx'.2] using hi''.2 j'
  apply Not.elim _ (h.PairwiseDisjoint i'_i'')
  simp_rw [onFun, comp, q8, not_exists, not_disjoint_iff, forall_iff_succ]
  refine ⟨⟨c.b 0, q36 h2i', q36 h2i''⟩, ?_⟩
  intro j₂
  by_cases hj₂ : j₂ = j
  · cases hj₂; refine ⟨x, ?_, ?_⟩
    · convert! hi'.2 j using 1; simp [i, p]
    apply h3x h2i'' i_i''.symm; convert! hi''.2 j using 1; simp [i, p', hj'.symm]
  by_cases h2j₂ : j₂ = j'
  · cases h2j₂; refine ⟨x', hx'.1, ?_⟩; convert! hi''.2 j' using 1; simp [p']
  refine ⟨(cs i).b j₂.succ, ?_, ?_⟩
  · convert! hi'.2 j₂ using 1; simp [p, hj₂]
  · convert! hi''.2 j₂ using 1; simp [p', h2j₂]

variable {h v}

/-- The same result that `q43` cannot lie on the boundary of the valley written as inequalities. -/
theorem q50 (j : Fin n) :
    c.tail.b j < (cs (q43 h v)).tail.b j ∧
      (cs (q43 h v)).tail.b j + (cs (q43 h v)).w < c.tail.b j + c.w := by
  have := q49 h v j
  simp only [q34, not_or] at this; obtain ⟨h1, h2⟩ := this
  constructor
  · apply lt_of_le_of_ne (q37 q44 _) h1
  apply lt_of_le_of_ne _ h2
  apply ((Ico_subset_Ico_iff _).mp (q35 q44 j)).2
  simp [hw]

/-- The top of `q43` gives rise to a new valley, since the neighbouring cubes extend further upward
  than `q43`. -/
theorem q51 :
    let c' := (cs (q43 h v)).q17
    (c'.q12 ⊆ ⋃ i : ι, (cs i).q12) ∧
    (∀ i, (cs i).b 0 = c'.b 0 →
      (∃ x, x ∈ (cs i).tail.q4 ∩ c'.tail.q4) → (cs i).tail.q4 ⊆ c'.tail.q4) := by
  dsimp only
  let i := q43 h v; have hi : i ∈ q33 cs c := q44
  refine ⟨?_, ?_⟩
  · intro p; apply h.q30 q47
  · rintro i' hi' ⟨p2, hp2, h2p2⟩; simp only [q19] at hi'
    by_contra h2i'
    rw [q18] at h2p2
    simp only [not_subset, q18] at h2i'
    rcases h2i' with ⟨p1, hp1, h2p1⟩
    have : ∃ p3, p3 ∈ (cs i').tail.q4 ∧ p3 ∉ (cs i).tail.q4 ∧ p3 ∈ c.tail.q4 := by
      simp only [q4, not_forall, mem_ofPred_eq] at h2p1; obtain ⟨j, hj⟩ := h2p1
      rcases q0 (q50 j).1 (by simp [hw]) (q50 j).2
          (le_trans (hp2 j).1 <| le_of_lt (h2p2 j).2) (le_trans (h2p2 j).1 <| le_of_lt (hp2 j).2)
          ⟨hj, hp1 j⟩ with
        ⟨w, hw, h2w, h3w⟩
      refine ⟨fun j' => if j' = j then w else p2 j', ?_, ?_, ?_⟩
      · intro j'; by_cases h : j' = j
        · simp only [if_pos h]; exact h ▸ h3w
        · simp only [if_neg h]; exact hp2 j'
      · simp only [q4, not_forall, mem_ofPred_eq]; use j; rw [if_pos rfl]; convert! h2w
      · intro j'; by_cases h : j' = j
        · simp only [if_pos h, q11]; exact h ▸ hw
        · simp only [if_neg h]; apply hi.2; apply h2p2
    rcases this with ⟨p3, h1p3, h2p3, h3p3⟩
    let p := @cons n (fun _ => ℝ) (c.b 0) p3
    have hp : p ∈ c.q12 := by refine ⟨rfl, ?_⟩; rwa [tail_cons]
    rcases v.1 hp with ⟨_, ⟨i'', rfl⟩, hi''⟩
    have h2i'' : i'' ∈ q33 cs c := by
      use hi''.1.symm; apply v.2.1 i'' hi''.1.symm
      use tail p; constructor
      · exact hi''.2
      · rw [tail_cons]; exact h3p3
    have h3i'' : (cs i).w < (cs i'').w := by
      apply q46 _ h2i''; rintro rfl; apply h2p3; convert! hi''.2
    let p' := @cons n (fun _ => ℝ) (cs i).q14 p3
    have hp' : p' ∈ (cs i').q4 := by simpa [i, p', q4, forall_iff_succ, hi'.symm] using! h1p3
    have h2p' : p' ∈ (cs i'').q4 := by
      simp only [p', q4, forall_iff_succ, cons_succ, cons_zero, mem_ofPred_eq]
      refine ⟨?_, by simpa [q4] using! hi''.2⟩
      have : (cs i).b 0 = (cs i'').b 0 := by rw [hi.1, h2i''.1]
      simp [q2, q1, q14, this, h3i'']
    apply not_disjoint_iff.mpr ⟨p', hp', h2p'⟩
    apply h.PairwiseDisjoint
    rintro rfl
    apply (cs i).q16
    rw [← hi', ← hi''.1, hi.1]
    rfl

omit h v

/-- The descent reaches a minimum cube with another cube of the same width directly on top. -/
theorem q52 [Nontrivial ι] (h : Correct cs) :
    ∃ c, ∃ v : q31 cs c, ∃ j : ι,
      (cs j).b 0 = (cs (q43 h v)).q14 ∧
      (cs j).w = (cs (q43 h v)).w ∧
      ∀ k : Fin n, (cs j).b k.succ = (cs (q43 h v)).b k.succ := by
  classical
  let s : Set ι := {i | ∃ c, ∃ v : q31 cs c, q43 h v = i}
  have hs : s.Nonempty := ⟨_, _, q32 h, rfl⟩
  obtain ⟨i, ⟨c, v, hi⟩, hmin⟩ :=
    s.exists_min_image (fun i => (cs i).w) (Set.toFinite _) hs
  subst i
  let d := (cs (q43 h v)).q17
  obtain ⟨cover, contained⟩ := q51 (h := h) (v := v)
  have hnv : ¬ q31 cs d := by
    intro vv
    have hlt := q39 h vv (q44 (h := h) (v := vv))
    exact (not_lt_of_ge (hmin _ ⟨d, vv, rfl⟩)) hlt
  have hex : ∃ j : ι, (cs j).b 0 = d.b 0 ∧
      (cs j).tail.q4 ⊆ d.tail.q4 ∧ (cs j).w = d.w := by
    by_contra! he
    exact hnv ⟨cover, contained, he⟩
  obtain ⟨j, hj, hsub, hw⟩ := hex
  refine ⟨c, v, j, hj, hw, fun k => ?_⟩
  have hsub' := Cube.q7.1 hsub k
  rw [Cube.q18] at hsub'
  simp only [q2] at hsub'
  obtain ⟨hl, hu⟩ := (Ico_subset_Ico_iff (by simp [Cube.hw])).mp hsub'
  change (cs j).w = (cs (q43 h v)).w at hw
  change (cs (q43 h v)).b k.succ ≤ (cs j).b k.succ at hl
  change (cs j).b k.succ + (cs j).w ≤
    (cs (q43 h v)).b k.succ + (cs (q43 h v)).w at hu
  linarith

end

private def q53 {d : ℕ} (c : Cube d) : Set (Fin d → ℝ) :=
  {p | ∀ j, p j ∈ Icc (c.b j) (c.b j + c.w)}

private def q54 {d : ℕ} (c : Cube d) : Set (Fin d → ℝ) :=
  {p | ∀ j, p j ∈ Ioo (c.b j) (c.b j + c.w)}

private theorem q55 {ι : Type} [Finite ι] {cs : ι → Cube 3}
    (bounds : ∀ i j, 0 ≤ (cs i).b j ∧ (cs i).b j + (cs i).w ≤ 1)
    (cover : ∀ p ∈ q53 (q20 : Cube 3), ∃ i, p ∈ q53 (cs i))
    (disj : Pairwise (fun i j => Disjoint (q54 (cs i)) (q54 (cs j))))
    (sameFloor : ∀ ⦃i j⦄, (cs i).b 0 = (cs j).b 0 → (cs i).w = (cs j).w → i = j) :
    Correct (n := 2) cs := by
  classical
  refine ⟨?_, ?_, sameFloor, by decide⟩
  · intro i j hij
    rw [onFun, comp_apply, comp_apply, Set.disjoint_left]
    intro p hi hj
    let q : Fin 3 → ℝ := fun k => (p k + min ((cs i).b k + (cs i).w)
      ((cs j).b k + (cs j).w)) / 2
    have pq (k : Fin 3) : p k < q k := by
      dsimp [q]
      have hv := lt_min (hi k).2 (hj k).2
      linarith
    have hd := Set.disjoint_left.mp (disj hij)
    apply hd (a := q)
    · intro k
      exact ⟨lt_of_le_of_lt (hi k).1 (pq k), by
        have h₁ := (hi k).2
        have h₂ := min_le_left ((cs i).b k + (cs i).w) ((cs j).b k + (cs j).w)
        dsimp [q]
        linarith⟩
    · intro k
      exact ⟨lt_of_le_of_lt (hj k).1 (pq k), by
        have h₁ := (hj k).2
        have h₂ := min_le_right ((cs i).b k + (cs i).w) ((cs j).b k + (cs j).w)
        dsimp [q]
        linarith⟩
  · ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩ k
      rw [q21]
      exact ⟨le_trans (bounds i k).1 (hi k).1, lt_of_lt_of_le (hi k).2 (bounds i k).2⟩
    · intro hp
      have hp' (k : Fin 3) : p k ∈ Ico (0 : ℝ) 1 := by
        simpa only [q21] using hp k
      let s (k : Fin 3) : Set ℝ := {1} ∪ Set.range (fun i => (cs i).b k)
      have select (k : Fin 3) : ∃ q : ℝ, p k < q ∧ q < 1 ∧
          ∀ i, (cs i).b k ≤ q → (cs i).b k ≤ p k := by
        have hs : (s k ∩ Ioi (p k)).Nonempty := ⟨1, Or.inl rfl, (hp' k).2⟩
        have hfin : (s k ∩ Ioi (p k)).Finite :=
          ((Set.finite_singleton _).union (Set.finite_range _)).subset
            Set.inter_subset_left
        obtain ⟨u, ⟨hu, hpku⟩, hmin⟩ := Set.exists_min_image _ id hfin hs
        have hpu : p k < u := hpku
        have hu1 : u ≤ 1 := hmin 1 ⟨Or.inl rfl, (hp' k).2⟩
        refine ⟨(p k + u) / 2, by linarith, by linarith, ?_⟩
        intro i hqi
        by_contra! hpi
        have h := hmin ((cs i).b k) ⟨Or.inr ⟨i, rfl⟩, hpi⟩
        change u ≤ (cs i).b k at h
        linarith
      choose q hqp hq1 hq using select
      obtain ⟨i, hi⟩ := cover q fun k => by
        change 0 ≤ q k ∧ q k ≤ 0 + 1
        exact ⟨le_of_lt (lt_of_le_of_lt (hp' k).1 (hqp k)), by linarith [hq1 k]⟩
      exact ⟨i, fun k => ⟨hq k i (hi k).1, lt_of_lt_of_le (hqp k) (hi k).2⟩⟩

private def q56 (c : Cube 3) : Cube 3 :=
  ⟨fun j => if j = 0 then 1 - (c.b 0 + c.w) else c.b j, c.w, c.hw⟩

private def q57 (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => if j = 0 then 1 - p 0 else p j

private theorem q58 (c : Cube 3) (p : Fin 3 → ℝ) :
    p ∈ q53 (q56 c) ↔ q57 p ∈ q53 c := by
  change (∀ k, p k ∈ Icc _ _) ↔ (∀ k, q57 p k ∈ Icc _ _)
  constructor <;> intro h k <;> specialize h k
  all_goals
    by_cases hk : k = 0
    · subst k
      simp only [q56, q57, if_true, mem_Icc] at *
      constructor <;> linarith
    · simpa only [q56, q57, if_neg hk] using h

private theorem q59 (c : Cube 3) (p : Fin 3 → ℝ) :
    p ∈ q54 (q56 c) ↔ q57 p ∈ q54 c := by
  change (∀ k, p k ∈ Ioo _ _) ↔ (∀ k, q57 p k ∈ Ioo _ _)
  constructor <;> intro h k <;> specialize h k
  all_goals
    by_cases hk : k = 0
    · subst k
      simp only [q56, q57, if_true, mem_Ioo] at *
      constructor <;> linarith
    · simpa only [q56, q57, if_neg hk] using h

private theorem q60 (p : Fin 3 → ℝ)
    (hp : p ∈ q53 (q20 : Cube 3)) :
    q57 p ∈ q53 (q20 : Cube 3) := by
  intro k
  by_cases hk : k = 0
  · subst k
    have h := hp 0
    change 0 ≤ p 0 ∧ p 0 ≤ 0 + 1 at h
    change 0 ≤ 1 - p 0 ∧ 1 - p 0 ≤ 0 + 1
    constructor <;> linarith
  · simpa only [q57, if_neg hk] using hp k


private theorem q61 {ι : Type} [Finite ι] {cs : ι → Cube 3}
    (bounds : ∀ i j, 0 ≤ (cs i).b j ∧ (cs i).b j + (cs i).w ≤ 1)
    (cover : ∀ p ∈ q53 (q20 : Cube 3), ∃ i, p ∈ q53 (cs i))
    (disj : Pairwise (fun i j => Disjoint (q54 (cs i)) (q54 (cs j))))
    {lower upper : ι} (horder : (cs lower).b 0 < (cs upper).b 0)
    (hwidth : (cs lower).w = (cs upper).w)
    (pair : ∀ ⦃i j⦄, i ≠ j → (cs i).w = (cs j).w →
      (i = lower ∧ j = upper) ∨ (i = upper ∧ j = lower)) : False := by
  classical
  have hne : lower ≠ upper := fun h => by simpa [h] using horder
  letI : Nontrivial ι := ⟨⟨lower, upper, hne⟩⟩
  have uniq : ∀ ⦃i j⦄, (cs i).b 0 = (cs j).b 0 → (cs i).w = (cs j).w → i = j := by
    intro i j hb hw
    by_contra hij
    rcases pair hij hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  let r : ι → Cube 3 := fun i => q56 (cs i)
  have rb (i : ι) : (r i).b 0 = 1 - ((cs i).b 0 + (cs i).w) := by
    simp [r, q56]
  have rtail (i : ι) : (r i).tail = (cs i).tail := by
    simp only [Cube.tail, Cube.mk.injEq, r, q56, and_true]
    funext j
    simp [Fin.tail, Fin.succ_ne_zero]
  have rwid (i : ι) : (r i).w = (cs i).w := rfl
  have orderR : (r upper).b 0 < (r lower).b 0 := by
    rw [rb, rb]
    linarith
  have hR : Correct (n := 2) r := by
    apply q55
    · intro i j
      by_cases h : j = 0
      · subst j
        rw [rb, rwid]
        obtain ⟨hl, hu⟩ := bounds i 0
        constructor <;> linarith
      · simpa only [r, q56, if_neg h] using bounds i j
    · intro p hp
      obtain ⟨i, hi⟩ := cover _ (q60 p hp)
      exact ⟨i, (q58 _ _).2 hi⟩
    · intro i j hij
      rw [Set.disjoint_left]
      exact fun p hi hj => Set.disjoint_left.mp (disj hij)
        ((q59 _ _).1 hi) ((q59 _ _).1 hj)
    · intro i j hb hw
      apply uniq _ hw
      rw [rb, rb] at hb
      change (cs i).w = (cs j).w at hw
      linarith
  let hC := q55 bounds cover disj uniq
  obtain ⟨c, v, j, hj, hw, ht⟩ := q52 hC
  obtain ⟨d, u, k, hk, q1, ht'⟩ := q52 hR
  have named : q43 hC v = lower ∧ j = upper := by
    have hlt : (cs (q43 hC v)).b 0 < (cs j).b 0 :=
      hj ▸ (cs (q43 hC v)).q15
    have hne' : q43 hC v ≠ j := by
      intro e
      exact (lt_irrefl _) (e ▸ hlt)
    rcases pair hne' hw.symm with ok | ⟨he, hf⟩
    · exact ok
    · rw [he, hf] at hlt
      exact False.elim (not_lt_of_gt horder hlt)
  have namedR : q43 hR u = upper ∧ k = lower := by
    have hlt : (r (q43 hR u)).b 0 < (r k).b 0 :=
      hk ▸ (r (q43 hR u)).q15
    have hne' : q43 hR u ≠ k := by
      intro e
      exact (lt_irrefl _) (e ▸ hlt)
    rcases pair hne' q1.symm with ⟨he, hf⟩ | ok
    · rw [he, hf] at hlt
      exact False.elim (not_lt_of_gt orderR hlt)
    · exact ok
  have hb : (cs upper).b 0 = (cs lower).b 0 + (cs lower).w := by
    simpa only [named.1, named.2, Cube.q14] using hj
  have htang : (cs upper).tail = (cs lower).tail := by
    have hcoords (a : Fin 2) : (cs upper).b a.succ = (cs lower).b a.succ := by
      simpa only [named.1, named.2] using ht a
    simp only [Cube.tail, Cube.mk.injEq]
    exact ⟨funext hcoords, hwidth.symm⟩
  have hc0 : (cs lower).b 0 = c.b 0 := by
    simpa only [named.1] using (q44 (h := hC) (v := v)).1
  have hd0 : (r upper).b 0 = d.b 0 := by
    simpa only [namedR.1] using (q44 (h := hR) (v := u)).1
  have cc (a : Fin 2) :
      c.tail.b a < (cs lower).tail.b a ∧
      (cs lower).tail.b a + (cs lower).w < c.tail.b a + c.w := by
    simpa only [named.1] using q50 (h := hC) (v := v) a
  have dd (a : Fin 2) :
      d.tail.b a < (cs lower).tail.b a ∧
      (cs lower).tail.b a + (cs lower).w < d.tail.b a + d.w := by
    simpa only [namedR.1, rtail, rwid, htang, ← hwidth] using
      q50 (h := hR) (v := u) a
  have collar (p : Fin 2 → ℝ) (hp : p ∈ c.tail.q4) (hp' : p ∈ d.tail.q4)
      (hout : p ∉ (cs lower).tail.q4) :
      ∃ a : ι, (cs a).w = (cs lower).w + (cs lower).w ∧
        Fin.cons ((cs upper).b 0) p ∈ (cs a).q4 := by
    have hc : Fin.cons (c.b 0) p ∈ c.q12 := by
      exact ⟨by simp, by simpa only [tail_cons] using hp⟩
    have hd : Fin.cons (d.b 0) p ∈ d.q12 := by
      exact ⟨by simp, by simpa only [tail_cons] using hp'⟩
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (v.1 hc)
    obtain ⟨b, hb'⟩ := Set.mem_iUnion.mp (u.1 hd)
    have ha0 : c.b 0 = (cs a).b 0 := by simpa only [cons_zero] using ha.1
    have hb0 : d.b 0 = (r b).b 0 := by simpa only [cons_zero] using hb'.1
    have hap : p ∈ (cs a).tail.q4 := by simpa only [tail_cons] using ha.2
    have hbp : p ∈ (r b).tail.q4 := by simpa only [tail_cons] using hb'.2
    have ha' : a ∈ q33 cs c := ⟨ha0.symm, v.2.1 a ha0.symm ⟨p, hap, hp⟩⟩
    have hb'' : b ∈ q33 r d := ⟨hb0.symm, u.2.1 b hb0.symm ⟨p, hbp, hp'⟩⟩
    have hae : q43 hC v ≠ a := by
      rw [named.1]
      exact fun e => hout (e.symm ▸ hap)
    have hbe : q43 hR u ≠ b := by
      rw [namedR.1]
      intro e
      apply hout
      simpa only [← e, rtail, htang] using hbp
    have hal := q46 (h := hC) (v := v) hae ha'
    have hbl := q46 (h := hR) (v := u) hbe hb''
    rw [named.1] at hal
    rw [namedR.1, rwid, rwid] at hbl
    have hbot : (cs a).b 0 = (cs lower).b 0 := ha0.symm.trans hc0.symm
    have htop : (cs b).b 0 + (cs b).w = (cs upper).b 0 + (cs upper).w := by
      rw [← hd0, rb, rb] at hb0
      linarith
    let point : Fin 3 → ℝ := Fin.cons ((cs upper).b 0) p
    have hpa : point ∈ (cs a).q4 := by
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [point, cons_zero, q2, mem_Ico, hbot]
        have hs := (cs lower).hw
        constructor <;> linarith
      · exact hap j
    have hpb : point ∈ (cs b).q4 := by
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [point, cons_zero, q2, mem_Ico]
        have hs := (cs upper).hw
        constructor <;> linarith
      · have hpB := hbp
        rw [rtail] at hpB
        exact hpB j
    have e : a = b := by
      by_contra hh
      exact Set.disjoint_left.mp (hC.PairwiseDisjoint hh) hpa hpb
    subst b
    exact ⟨a, by linarith, hpa⟩
  let x := (max (c.tail.b 0) (d.tail.b 0) + (cs lower).tail.b 0) / 2
  let y := (cs lower).tail.b 0 + (cs lower).w
  let p (t : ℝ) : Fin 2 → ℝ := Fin.cons t (fun _ => (cs lower).tail.b 1)
  have hx : x < (cs lower).tail.b 0 := by
    dsimp [x]
    linarith [max_lt (cc 0).1 (dd 0).1]
  have hxy : (cs lower).tail.b 0 < y := by
    dsimp [y]
    linarith [(cs lower).hw]
  have xl : c.tail.b 0 ≤ x ∧ d.tail.b 0 ≤ x := by
    have ha := le_max_left (c.tail.b 0) (d.tail.b 0)
    have hb := le_max_right (c.tail.b 0) (d.tail.b 0)
    dsimp [x]
    constructor <;> linarith [(cc 0).1, (dd 0).1]
  have holds (t : ℝ) (htx : x ≤ t) (hty : t ≤ y) :
      p t ∈ c.tail.q4 ∧ p t ∈ d.tail.q4 := by
    have h1 := cc 1
    have h2 := dd 1
    have hs := (cs lower).hw
    constructor <;> intro j <;> fin_cases j
    · exact ⟨xl.1.trans htx, hty.trans_lt (cc 0).2⟩
    · change c.tail.b 1 ≤ (cs lower).tail.b 1 ∧
        (cs lower).tail.b 1 < c.tail.b 1 + c.w
      exact ⟨h1.1.le, by linarith [h1.2]⟩
    · exact ⟨xl.2.trans htx, hty.trans_lt (dd 0).2⟩
    · change d.tail.b 1 ≤ (cs lower).tail.b 1 ∧
        (cs lower).tail.b 1 < d.tail.b 1 + d.w
      exact ⟨h2.1.le, by linarith [h2.2]⟩
  have hxy' := (hx.trans hxy).le
  have outsideX : p x ∉ (cs lower).tail.q4 := fun h => (not_le_of_gt hx) (h 0).1
  have outsideY : p y ∉ (cs lower).tail.q4 := fun h => (lt_irrefl y) (h 0).2
  obtain ⟨a, ha, hpa⟩ := collar _ (holds x le_rfl hxy').1 (holds x le_rfl hxy').2 outsideX
  obtain ⟨b, hb', hpb⟩ := collar _ (holds y hxy' le_rfl).1 (holds y hxy' le_rfl).2 outsideY
  have haL : a ≠ lower := by
    intro e
    have hs := (cs lower).hw
    rw [e] at ha
    linarith
  have hab : a ≠ b := by
    intro e
    subst b
    let q : Fin 3 → ℝ := Fin.cons ((cs upper).b 0) (p ((cs lower).tail.b 0))
    have hqu : q ∈ (cs upper).q4 := by
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact (cs upper).q3 0
      · have hel : p ((cs lower).tail.b 0) = (cs lower).tail.b := by
          funext k
          fin_cases k <;> rfl
        change p ((cs lower).tail.b 0) k ∈ (cs upper).tail.q2 k
        rw [hel, htang]
        exact (cs lower).tail.q3 k
    have hqa : q ∈ (cs a).q4 := by
      intro j
      refine Fin.cases (hpa 0) (fun k => ?_) j
      fin_cases k
      · exact ⟨(hpa 1).1.trans hx.le, hxy.trans (hpb 1).2⟩
      · exact hpa 2
    have haU : a ≠ upper := by
      intro hu
      have hs := (cs lower).hw
      rw [hu, ← hwidth] at ha
      linarith
    exact Set.disjoint_left.mp (hC.PairwiseDisjoint haU) hqa hqu
  rcases pair hab (ha.trans hb'.symm) with ⟨he, _⟩ | ⟨_, he⟩
  · exact haL he
  · have hs := (cs lower).hw
    rw [he] at hb'
    linarith

private theorem q62 {ι : Type} [Finite ι] {cs : ι → Cube 3}
    (bounds : ∀ i j, 0 ≤ (cs i).b j ∧ (cs i).b j + (cs i).w ≤ 1)
    (cover : ∀ p ∈ q53 (q20 : Cube 3), ∃ i, p ∈ q53 (cs i))
    (disj : Pairwise (fun i j => Disjoint (q54 (cs i)) (q54 (cs j))))
    {a b : ι} (hab : a ≠ b) (hw : (cs a).w = (cs b).w)
    (pair : ∀ ⦃i j⦄, i ≠ j → (cs i).w = (cs j).w →
      (i = a ∧ j = b) ∨ (i = b ∧ j = a)) : False := by
  classical
  have hdiff : ∃ k, (cs a).b k ≠ (cs b).b k := by
    by_contra! h
    let p : Fin 3 → ℝ := fun k => (cs a).b k + (cs a).w / 2
    have hp : p ∈ q54 (cs a) := fun k => by
      dsimp [p]
      have hs := (cs a).hw
      exact ⟨by linarith, by linarith⟩
    apply Set.disjoint_left.mp (disj hab) hp
    intro k
    simpa only [h k, hw] using hp k
  obtain ⟨k, hk⟩ := hdiff
  let e := Equiv.swap 0 k
  have he : e 0 = k := Equiv.swap_apply_left _ _
  let rs : ι → Cube 3 := fun i => ⟨(cs i).b ∘ e, (cs i).w, (cs i).hw⟩
  have rb i j : (rs i).b j = (cs i).b (e j) := rfl
  have rwid i : (rs i).w = (cs i).w := rfl
  have boundsR i j := bounds i (e j)
  have coverR : ∀ p ∈ q53 (q20 : Cube 3), ∃ i, p ∈ q53 (rs i) := by
    intro p hp
    obtain ⟨i, hi⟩ := cover (p ∘ e.symm) fun j => hp (e.symm j)
    refine ⟨i, fun j => ?_⟩
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, rb, rwid] using hi (e j)
  have disjR : Pairwise (fun i j => Disjoint (q54 (rs i)) (q54 (rs j))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hp hp'
    have hd := Set.disjoint_left.mp (disj hij)
    exact hd (a := p ∘ e.symm)
      (fun j => by simpa only [Function.comp_apply, rb, rwid, Equiv.apply_symm_apply] using hp (e.symm j))
      (fun j => by simpa only [Function.comp_apply, rb, rwid, Equiv.apply_symm_apply] using hp' (e.symm j))
  rcases lt_or_gt_of_ne hk with h | h
  · exact q61 (cs := rs) boundsR coverR disjR
      (by simpa only [rb, he] using h) hw pair
  · exact q61 (cs := rs) boundsR coverR disjR
      (by simpa only [rb, he] using h) hw.symm
      (fun {_ _} hij hwij => (pair hij hwij).symm)


open Filter Topology
open OMA.S_mo_469655 (Point axisAlignedCube)

private abbrev q63 := Point ≃ᵃⁱ[ℝ] Point

private abbrev q64 (j : Fin 3) : Point →L[ℝ] ℝ := EuclideanSpace.proj j

private def q65 (j : Fin 3) : Point := EuclideanSpace.single j 1

private theorem q66 (j k : Fin 3) :
    q64 j (q65 k) = if j = k then 1 else 0 := by
  change (EuclideanSpace.single k (1 : ℝ)) j = _
  by_cases h : j = k
  · subst j
    simp
  · simp [EuclideanSpace.single, h]

private def q67 (f : q63) (j : Fin 3) : Point →L[ℝ] ℝ :=
  (q64 j).comp f.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap

private def q68 (f : q63) (j : Fin 3) (p : Point) : ℝ :=
  q64 j (f.symm p)

private theorem q69 (f : q63) (j : Fin 3) :
    Continuous (q68 f j) := (q64 j).continuous.comp f.symm.continuous

private theorem q70 (f : q63) (j : Fin 3) (p v : Point) :
    q68 f j (p + v) = q68 f j p + q67 f j v := by
  have h := f.symm.map_vadd p v
  change f.symm (v + p) = f.symm.linearIsometryEquiv v + f.symm p at h
  rw [q68, add_comm p v, h, map_add, add_comm]
  rfl

private theorem q71 (f : q63) (j : Fin 3) (p : Point) :
    q68 f j p = q67 f j p + q68 f j 0 := by
  simpa only [zero_add, add_zero, add_comm] using q70 f j 0 p

private theorem q72 (f : q63) (j : Fin 3) :
    ∃ d : Point, q67 f j d = 1 := by
  refine ⟨f.symm.linearIsometryEquiv.symm (q65 j), ?_⟩
  change q64 j (f.symm.linearIsometryEquiv
    (f.symm.linearIsometryEquiv.symm (q65 j))) = 1
  rw [LinearIsometryEquiv.apply_symm_apply, q66, if_pos rfl]

private theorem q73 (f : q63) (j : Fin 3) : q67 f j ≠ 0 := by
  obtain ⟨d, hd⟩ := q72 f j
  intro h
  simp [h] at hd

private theorem q74 (j : Fin 3) :
    q67 (AffineIsometryEquiv.refl ℝ Point) j = q64 j := by
  ext p
  rfl

private def q75 (f : q63) (s : ℝ) : Set Point :=
  {p | ∀ j, q68 f j p ∈ Icc 0 s}

private def q76 (f : q63) (s : ℝ) : Set Point :=
  {p | ∀ j, q68 f j p ∈ Ioo 0 s}

private theorem q77 (f : q63) (s : ℝ) :
    q75 f s = f '' axisAlignedCube s := by
  ext p
  constructor
  · intro h
    exact ⟨f.symm p, h, f.apply_symm_apply p⟩
  · rintro ⟨x, hx, rfl⟩
    intro j
    change q64 j (f.symm (f x)) ∈ Icc 0 s
    rw [f.symm_apply_apply]
    exact hx j

private theorem q78 (f : q63) (s : ℝ) : IsClosed (q75 f s) := by
  simpa only [q75, Set.ofPred_forall, Set.preimage] using
    isClosed_iInter fun j : Fin 3 => isClosed_Icc.preimage (q69 f j)

private theorem q79 (f : q63) (s : ℝ) : IsOpen (q76 f s) := by
  simpa only [q76, Set.ofPred_forall, Set.preimage] using
    isOpen_iInter_of_finite fun j : Fin 3 =>
      isOpen_Ioo.preimage (q69 f j) (t := Ioo (0 : ℝ) s)

private theorem q80 (f : q63) (s : ℝ) :
    q76 f s ⊆ q75 f s :=
  fun _ hp j => Ioo_subset_Icc_self (hp j)

private theorem q81 (f : q63) (s : ℝ) :
    q76 f s ⊆ interior (q75 f s) :=
  interior_maximal (q80 f s) (q79 f s)

private theorem q82 (f : q63) {s : ℝ} (hs : 0 < s) :
    q75 f s ⊆ closure (q76 f s) := by
  intro p hp
  let x := f.symm p
  let center : Point := WithLp.toLp 2 (fun _ : Fin 3 => s / 2)
  let g (t : ℝ) := f ((1 - t) • x + t • center)
  have hgc : Continuous g := by
    apply f.continuous.comp
    fun_prop
  have hg0 : g 0 = p := by simp [g, x]
  have hlim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    rw [← hg0]
    exact hgc.continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto hlim
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have hlt : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [hpos, hlt] with t ht₀ ht₁
  intro j
  have h₀ : 0 < t := ht₀
  have h₁ : t < 1 := ht₁
  have hx : 0 ≤ q64 j x ∧ q64 j x ≤ s := hp j
  change q68 f j (g t) ∈ Ioo 0 s
  simp only [g, q68, f.symm_apply_apply, map_add, map_smul, smul_eq_mul, mem_Ioo]
  change 0 < (1 - t) * q64 j x + t * (s / 2) ∧
    (1 - t) * q64 j x + t * (s / 2) < s
  have hnon := mul_nonneg (sub_nonneg.mpr h₁.le) hx.1
  have hpv := mul_pos h₀ (half_pos hs)
  have hbound := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr h₁.le)
  constructor <;> nlinarith

private theorem q83 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p d : E) : Tendsto (fun t : ℝ => p + t • d) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
  have h : Continuous (fun t : ℝ => p + t • d) := by fun_prop
  have h' := (h.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi (0 : ℝ))
  change Tendsto _ _ (𝓝 (p + (0 : ℝ) • d)) at h'
  simpa only [zero_smul, add_zero] using h'

private theorem q84 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E →L[ℝ] ℝ) (hne : F ≠ 0) (a : ℝ) : Dense {x | F x ≠ a} := by
  have hdir : ∃ d, F d ≠ 0 := by
    by_contra! h
    apply hne
    ext d
    exact h d
  obtain ⟨d, hd⟩ := hdir
  intro p
  by_cases hp : F p = a
  · apply mem_closure_of_tendsto (q83 p d)
    have hpos : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
    filter_upwards [hpos] with t ht
    have ht0 : 0 < t := ht
    simp only [map_add, map_smul, smul_eq_mul, hp, ne_eq, add_eq_left]
    exact mul_ne_zero ht0.ne' hd
  · exact subset_closure hp

private theorem q85 {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite J] (F : J → E →L[ℝ] ℝ) (hF : ∀ j, F j ≠ 0) (a : J → ℝ)
    {U : Set E} (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ x ∈ U, ∀ j, F j x ≠ a j := by
  classical
  letI : Fintype J := Fintype.ofFinite J
  have H (s : Finset J) : ∀ V : Set E, IsOpen V → V.Nonempty →
      ∃ x ∈ V, ∀ j ∈ s, F j x ≠ a j := by
    induction s using Finset.induction_on with
    | empty =>
      rintro V _ ⟨x, hx⟩
      exact ⟨x, hx, by simp⟩
    | @insert k s hk ih =>
      intro V hV hVn
      let W : Set E := {x | F k x ≠ a k}
      have hW : IsOpen W := (isClosed_singleton.preimage (F k).continuous).isOpen_compl
      obtain ⟨x, hxW, hxV⟩ := (q84 (F k) (hF k) (a k)).exists_mem_open hV hVn
      obtain ⟨y, ⟨hyV, hyW⟩, hy⟩ := ih (V ∩ W) (hV.inter hW) ⟨x, hxV, hxW⟩
      refine ⟨y, hyV, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hyW
      · exact hy j hj
  obtain ⟨x, hx, hf⟩ := H Finset.univ U hU hUn
  exact ⟨x, hx, fun j => hf j (Finset.mem_univ _)⟩

private theorem q86 (N F : Point →L[ℝ] ℝ) (d : Point)
    (hd : N d = 1) (hF : F ≠ 0) (hn : ¬ ∃ a : ℝ, a ≠ 0 ∧ F = a • N) :
    F.domRestrict N.ker ≠ 0 := by
  intro e
  have hcalc (x : Point) : F x = F d * N x := by
    let y := x - N x • d
    have hy : y ∈ N.ker := by
      change N (x - N x • d) = 0
      simp [hd]
    have hzero := DFunLike.congr_fun e ⟨y, hy⟩
    change F (x - N x • d) = 0 at hzero
    simp only [map_sub, map_smul, smul_eq_mul] at hzero
    linarith
  have he : F = F d • N := by
    ext x
    exact hcalc x
  apply hn
  refine ⟨F d, ?_, he⟩
  intro hzero
  apply hF
  simpa [hzero] using he

/-- A facet q67 cannot disappear as one moves through a finite cubical dissection.
Choose the highest facet among tiles with that q67 and cross it at an interior point
that avoids the faces of every tile having a different q67. -/
private theorem q87 {ι : Type} [Finite ι] (s : ι → ℝ) (f : ι → q63)
    (hs : ∀ i, 0 < s i)
    (cover : (⋃ i, q75 (f i) (s i)) = axisAlignedCube 1)
    (disj : Pairwise (fun i j => Disjoint (interior (q75 (f i) (s i)))
      (interior (q75 (f j) (s j)))))
    (i₀ : ι) (j₀ : Fin 3) :
    ∃ k : Fin 3, ∃ a : ℝ, a ≠ 0 ∧ q67 (f i₀) j₀ = a • q64 k := by
  classical
  by_contra hn
  let N := q67 (f i₀) j₀
  obtain ⟨d, hd⟩ : ∃ d, N d = 1 := q72 (f i₀) j₀
  let parallel (i : ι) : Prop := ∃ j a, a ≠ (0 : ℝ) ∧ q67 (f i) j = a • N
  let A := {i : ι // parallel i}
  have hA : Nonempty A := ⟨⟨i₀, j₀, 1, one_ne_zero, by simp [N]⟩⟩
  have hex (i : A) : ∃ j a, a ≠ (0 : ℝ) ∧ q67 (f i) j = a • N := i.2
  choose axis scl hscl hnorm using hex
  let face (i : A) : ℝ := if 0 < scl i then s i else 0
  let height (i : A) : ℝ :=
    (face i - q68 (f i) (axis i) 0) / scl i
  have heightBound (i : A) (x : Point) (hx : x ∈ q75 (f i) (s i)) :
      N x ≤ height i := by
    have hloc := q71 (f i) (axis i) x
    rw [hnorm i] at hloc
    change q68 (f i) (axis i) x = scl i * N x +
      q68 (f i) (axis i) 0 at hloc
    have hb := hx (axis i)
    change 0 ≤ q68 (f i) (axis i) x ∧
      q68 (f i) (axis i) x ≤ s i at hb
    by_cases hpos : 0 < scl i
    · dsimp only [height, face]
      rw [if_pos hpos, le_div_iff₀ hpos]
      linarith
    · have hneg : scl i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hscl i)
      dsimp only [height, face]
      rw [if_neg hpos, le_div_iff_of_neg hneg]
      linarith
  obtain ⟨m, _, hm⟩ := Set.exists_max_image (Set.univ : Set A) height
    (Set.toFinite _) Set.univ_nonempty
  let base : Point := WithLp.toLp 2
    (fun j : Fin 3 => if j = axis m then face m else s m / 2)
  let p₀ := f m base
  have hbase (j : Fin 3) : q68 (f m) j p₀ =
      if j = axis m then face m else s m / 2 := by
    simp [q68, p₀, base]
  have hp₀ : N p₀ = height m := by
    have hloc := q71 (f m) (axis m) p₀
    rw [hnorm m, hbase, if_pos rfl] at hloc
    change face m = scl m * N p₀ + q68 (f m) (axis m) 0 at hloc
    apply (eq_div_iff (hscl m)).2
    linarith
  let H := N.ker
  let q (v : H) := p₀ + (v : Point)
  have q_cont : Continuous q := continuous_const.add continuous_subtype_val
  have hq (v : H) : N (q v) = height m := by
    change N (p₀ + (v : Point)) = height m
    have hz : N (v : Point) = 0 := v.property
    rw [map_add, hp₀, hz, add_zero]
  let U : Set H := {v | ∀ j : {j : Fin 3 // j ≠ axis m},
      q68 (f m) j (q v) ∈ Ioo 0 (s m)}
  have hU : IsOpen U := by
    simpa only [U, Set.ofPred_forall, Set.preimage, Function.comp_apply] using isOpen_iInter_of_finite
      (fun j : {j : Fin 3 // j ≠ axis m} =>
        isOpen_Ioo.preimage ((q69 (f m) j).comp q_cont)
          (t := Ioo (0 : ℝ) (s m)))
  have hUn : U.Nonempty := by
    refine ⟨0, fun j => ?_⟩
    change q68 (f m) j (p₀ + 0) ∈ Ioo 0 (s m)
    rw [add_zero, hbase, if_neg j.2]
    have h := hs m
    exact ⟨half_pos h, by linarith⟩
  let B := {i : ι // ¬ parallel i}
  let G := Option B
  let g : G → q63 := fun i => i.elim (AffineIsometryEquiv.refl ℝ Point) (fun k => f k)
  let w : G → ℝ := fun i => i.elim 1 (fun k => s k)
  have hbad (i : G) (j : Fin 3) :
      ¬ ∃ a : ℝ, a ≠ 0 ∧ q67 (g i) j = a • N := by
    rintro ⟨a, ha, he⟩
    cases i with
    | none =>
      change q67 (AffineIsometryEquiv.refl ℝ Point) j = a • N at he
      rw [q74] at he
      apply hn
      refine ⟨j, a⁻¹, inv_ne_zero ha, ?_⟩
      change N = a⁻¹ • q64 j
      rw [he, smul_smul, inv_mul_cancel₀ ha, one_smul]
    | some k => exact k.2 ⟨j, a, ha, he⟩
  let J := (G × Fin 3) × Bool
  let rows (k : J) : H →L[ℝ] ℝ := (q67 (g k.1.1) k.1.2).domRestrict H
  let level (k : J) : ℝ :=
    (if k.2 then w k.1.1 else 0) - q68 (g k.1.1) k.1.2 p₀
  obtain ⟨v, hv, havoids⟩ := q85 rows
    (fun k => q86 N _ d hd (q73 _ _) (hbad k.1.1 k.1.2))
    level hU hUn
  let p := q v
  have hp : p ∈ q75 (f m) (s m) := by
    intro j
    by_cases hj : j = axis m
    · subst j
      have hloc := q71 (f m) (axis m) p
      rw [hnorm m] at hloc
      change q68 (f m) (axis m) p =
        scl m * N p + q68 (f m) (axis m) 0 at hloc
      rw [hq v, ← hp₀] at hloc
      have hp₀loc := q71 (f m) (axis m) p₀
      rw [hnorm m, hbase, if_pos rfl] at hp₀loc
      change face m = scl m * N p₀ + q68 (f m) (axis m) 0 at hp₀loc
      rw [hloc, ← hp₀loc]
      have h := hs m
      by_cases hh : 0 < scl m <;> simp [face, hh, h.le]
    · exact Ioo_subset_Icc_self (hv ⟨j, hj⟩)
  have strict (i : G) (hx : p ∈ q75 (g i) (w i)) :
      p ∈ q76 (g i) (w i) := by
    intro j
    have hb := hx j
    have hloc := q70 (g i) j p₀ (v : Point)
    have hne (b : Bool) : q68 (g i) j p ≠ (if b then w i else 0) := by
      intro h
      apply havoids ((i, j), b)
      change q67 (g i) j (v : Point) =
        (if b then w i else 0) - q68 (g i) j p₀
      change q68 (g i) j (p₀ + (v : Point)) = _ at h
      linarith
    exact ⟨lt_of_le_of_ne hb.1 (by simpa using (hne false).symm),
      lt_of_le_of_ne hb.2 (by simpa using hne true)⟩
  have hpBig : p ∈ q76 (g none) (w none) := by
    apply strict none
    have hmem : p ∈ ⋃ i, q75 (f i) (s i) := Set.mem_iUnion.mpr ⟨m, hp⟩
    rw [cover] at hmem
    exact hmem
  let O := ⋃ k : B, q75 (f k) (s k)
  have hO : IsClosed O := isClosed_iUnion_of_finite (fun k => q78 (f k) (s k))
  have ray := q83 p d
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + t • d ∈ q76 (g none) (w none) :=
    ray.eventually_mem ((q79 _ _).mem_nhds hpBig)
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have ho : p ∈ O := by
    apply hO.mem_of_tendsto ray
    filter_upwards [hevent, hpos] with t ht ht₀
    have hval : height m < N (p + t • d) := by
      have ht' : 0 < t := ht₀
      simp only [map_add, map_smul, smul_eq_mul, hd, mul_one, p, hq]
      linarith
    have hb : p + t • d ∈ axisAlignedCube 1 := q80 _ _ ht
    rw [← cover] at hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
    by_cases he : parallel i
    · let a : A := ⟨i, he⟩
      exact False.elim (not_lt_of_ge ((heightBound a _ hi).trans (hm a trivial)) hval)
    · exact Set.mem_iUnion.mpr ⟨⟨i, he⟩, hi⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ho
  have hpK := strict (some k) hk
  have hnmk : (m : ι) ≠ (k : ι) := fun he => k.2 (he ▸ m.2)
  have hpcl := q82 (f m) (hs m) hp
  have hK : IsOpen (q76 (f k) (s k)) := q79 _ _
  obtain ⟨x, hxK, hxM⟩ := mem_closure_iff.1 hpcl _ hK hpK
  exact Set.disjoint_left.mp (disj hnmk)
    (q81 _ _ hxM) (q81 _ _ hxK)


private theorem q88 (j : Fin 3) : ‖q65 j‖ = 1 := by
  simp [q65, EuclideanSpace.single, PiLp.norm_single]

private theorem q89 (j : Fin 3) (p : Point) : |q64 j p| ≤ ‖p‖ := by
  change |p j| ≤ ‖p‖
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p j

private theorem q90 (f : q63) (j k : Fin 3) {a : ℝ}
    (he : q67 f j = a • q64 k) : a = 1 ∨ a = -1 := by
  have eval (p : Point) : q67 f j p = a * q64 k p := by rw [he]; rfl
  have evalK : q64 j (f.symm.linearIsometryEquiv (q65 k)) = a := by
    change q67 f j (q65 k) = a
    rw [eval, q66, if_pos rfl, mul_one]
  have hle := q89 j (f.symm.linearIsometryEquiv (q65 k))
  simp only [evalK, LinearIsometryEquiv.norm_map, q88] at hle
  let p := f.symm.linearIsometryEquiv.symm (q65 j)
  have hpn : ‖p‖ = 1 := by simp [p, q88]
  have hp : a * q64 k p = 1 := by
    rw [← eval]
    change q64 j (f.symm.linearIsometryEquiv (f.symm.linearIsometryEquiv.symm (q65 j))) = 1
    rw [LinearIsometryEquiv.apply_symm_apply, q66, if_pos rfl]
  have hw := (q89 k p).trans_eq hpn
  have hge : 1 ≤ |a| := by
    calc
      1 = |a * q64 k p| := by rw [hp, abs_one]
      _ = |a| * |q64 k p| := abs_mul _ _
      _ ≤ |a| := by simpa using mul_le_mul_of_nonneg_left hw (abs_nonneg a)
  have ha : |a| = 1 := le_antisymm hle hge
  by_cases h : 0 ≤ a
  · exact Or.inl ((abs_of_nonneg h).symm.trans ha)
  · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h)] at ha; linarith)

private theorem q91 (f : q63) (s : ℝ)
    (aligned : ∀ j : Fin 3, ∃ k : Fin 3, ∃ a : ℝ, a ≠ 0 ∧ q67 f j = a • q64 k) :
    ∃ b : Fin 3 → ℝ,
      (∀ p : Point, p ∈ q75 f s ↔ ∀ k, p k ∈ Icc (b k) (b k + s)) ∧
      (∀ p : Point, p ∈ q76 f s ↔ ∀ k, p k ∈ Ioo (b k) (b k + s)) := by
  classical
  choose k a ha hn using aligned
  have eval (j : Fin 3) (p : Point) : q67 f j p = a j * q64 (k j) p := by
    rw [hn j]
    rfl
  have hi : Function.Injective k := by
    intro j l he
    by_contra hj
    let p := f.symm.linearIsometryEquiv.symm (q65 j)
    have hp (r : Fin 3) : q67 f r p = if r = j then 1 else 0 := by
      change q64 r (f.symm.linearIsometryEquiv
        (f.symm.linearIsometryEquiv.symm (q65 j))) = _
      rw [LinearIsometryEquiv.apply_symm_apply, q66]
    have hr := hp l
    rw [if_neg (Ne.symm hj), eval] at hr
    have hz := (mul_eq_zero.mp hr).resolve_left (ha l)
    have hh := hp j
    rw [if_pos rfl, eval, he, hz, mul_zero] at hh
    norm_num at hh
  let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective k ⟨hi, Finite.surjective_of_injective hi⟩
  let b (i : Fin 3) :=
    if a (e.symm i) = 1 then -q68 f (e.symm i) 0
    else q68 f (e.symm i) 0 - s
  have ek (j : Fin 3) : e j = k j := rfl
  have b_apply (j : Fin 3) :
      b (k j) = if a j = 1 then -q68 f j 0 else q68 f j 0 - s := by
    simp only [← ek j, b, Equiv.symm_apply_apply]
  have hlocal (j : Fin 3) (p : Point) :
      q68 f j p = a j * p (k j) + q68 f j 0 := by
    rw [q71, eval]
    rfl
  have hclosed (j : Fin 3) (p : Point) :
      q68 f j p ∈ Icc 0 s ↔ p (k j) ∈ Icc (b (k j)) (b (k j) + s) := by
    rw [hlocal, b_apply]
    rcases q90 f j (k j) (hn j) with h | h
    · rw [h, if_pos rfl, one_mul, mem_Icc, mem_Icc]
      constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]
    · rw [h, if_neg (by norm_num : (-1 : ℝ) ≠ 1), neg_one_mul, mem_Icc, mem_Icc]
      constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]
  have hopen (j : Fin 3) (p : Point) :
      q68 f j p ∈ Ioo 0 s ↔ p (k j) ∈ Ioo (b (k j)) (b (k j) + s) := by
    rw [hlocal, b_apply]
    rcases q90 f j (k j) (hn j) with h | h
    · rw [h, if_pos rfl, one_mul, mem_Ioo, mem_Ioo]
      constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]
    · rw [h, if_neg (by norm_num : (-1 : ℝ) ≠ 1), neg_one_mul, mem_Ioo, mem_Ioo]
      constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]
  refine ⟨b, fun p => ⟨?_, ?_⟩, fun p => ⟨?_, ?_⟩⟩
  · intro h i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact (hclosed j p).1 (h j)
  · exact fun h j => (hclosed j p).2 (h (k j))
  · intro h i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact (hopen j p).1 (h j)
  · exact fun h j => (hopen j p).2 (h (k j))

theorem q92 (n : ℕ) (h : OMA.S_mo_469655.AdmitsDissection n) : False := by
  classical
  obtain ⟨s, f, hs, hcover, hdisj, i, j, hij, hpair⟩ := h
  change (⋃ k, f k '' axisAlignedCube (s k)) = axisAlignedCube 1 at hcover
  change Pairwise (fun i j => Disjoint (interior (f i '' axisAlignedCube (s i)))
    (interior (f j '' axisAlignedCube (s j)))) at hdisj
  simp only [← q77] at hcover hdisj
  have hspos (k) : 0 < s k := (hs k).1
  choose b hc ho using fun k =>
    q91 (f k) (s k) (q87 s f hspos hcover hdisj k)
  let cs (k : Fin n) : Cube 3 := ⟨b k, s k, hspos k⟩
  have hbound (k : Fin n) (a : Fin 3) :
      0 ≤ (cs k).b a ∧ (cs k).b a + (cs k).w ≤ 1 := by
    let p : Point := WithLp.toLp 2 (b k)
    let q : Point := WithLp.toLp 2 (fun z => b k z + s k)
    have px : p ∈ q75 (f k) (s k) := (hc k p).2 fun z =>
      ⟨le_rfl, le_add_of_nonneg_right (hspos k).le⟩
    have qx : q ∈ q75 (f k) (s k) := (hc k q).2 fun z =>
      ⟨le_add_of_nonneg_right (hspos k).le, le_rfl⟩
    have pz : p ∈ axisAlignedCube 1 := hcover ▸ Set.mem_iUnion.mpr ⟨k, px⟩
    have qz : q ∈ axisAlignedCube 1 := hcover ▸ Set.mem_iUnion.mpr ⟨k, qx⟩
    exact ⟨(pz a).1, (qz a).2⟩
  have hcov : ∀ p ∈ q53 (q20 : Cube 3), ∃ k, p ∈ q53 (cs k) := by
    intro p hp
    let q : Point := WithLp.toLp 2 p
    have hq : q ∈ axisAlignedCube 1 := fun z => by simpa only [q20, zero_add] using hp z
    rw [← hcover] at hq
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hq
    exact ⟨k, (hc k q).1 hk⟩
  have hdis : Pairwise (fun i j => Disjoint (q54 (cs i)) (q54 (cs j))) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro p hp hq
    let z : Point := WithLp.toLp 2 p
    have hpk : z ∈ q76 (f k) (s k) := (ho k z).2 hp
    have hql : z ∈ q76 (f l) (s l) := (ho l z).2 hq
    exact Set.disjoint_left.mp (hdisj hkl)
      (q81 _ _ hpk) (q81 _ _ hql)
  apply q62 (cs := cs) hbound hcov hdis hij.ne
    ((hpair i j hij).2 ⟨rfl, rfl⟩)
  intro k l hkl hw
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · exact Or.inl ((hpair k l hlt).1 hw)
  · have h := (hpair l k hlt).1 hw.symm
    exact Or.inr ⟨h.2, h.1⟩


end

end OMA.CubeDissection

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469655.main) := by
  rintro ⟨n, hn⟩
  exact OMA.CubeDissection.q92 n hn.1
