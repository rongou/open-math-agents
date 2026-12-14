/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 46793a8e7f8dc770dd83307edcde1e1ac0bb8255).
Proof from @marcusbuffett (PR #169451, commit fef4e6c37f4e4fa3f63bfd76872539fd081437cd).
Source: https://github.com/lefttosolve2/open-math-agents/blob/fef4e6c37f4e4fa3f63bfd76872539fd081437cd/proofs/arxiv-2408.07039.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2408_07039

/-!
Question 5.18 was answered by Abbadini and Hofmann, arXiv:2611.20113.
Here a rational-cut construction gives the continuous nonexpansive
extension needed for regular injectivity of each interval.
-/

open Set Filter Topology

namespace Topometric

private def Fringe {X : Type*} (d : X → X → ℝ) (f : X → ℝ)
    (A : Set X) (t : ℝ) : Set X :=
  {y | ∃ x ∈ A, f x + d x y ≤ t}

private theorem fringeClosed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (d : X → X → ℝ) (hd : LowerSemicontinuous (fun p : X × X => d p.1 p.2))
    (f : X → ℝ) (hf : LowerSemicontinuous f)
    (A : Set X) (hA : IsClosed A) (t : ℝ) : IsClosed (Fringe d f A t) := by
  have hsub : IsClosed {p : X × X | f p.1 + d p.1 p.2 ≤ t} :=
    ((hf.comp continuous_fst).add hd).isClosed_preimage t
  have H := isClosedMap_snd_of_compactSpace _
    ((hA.preimage continuous_fst).inter hsub)
  convert H using 1
  ext y
  constructor
  · rintro ⟨x, hx, hcost⟩
    exact ⟨(x, y), ⟨hx, hcost⟩, rfl⟩
  · rintro ⟨⟨x, z⟩, ⟨hx, hcost⟩, rfl⟩
    exact ⟨x, hx, hcost⟩

/-- Separate two countable unions when each is disjoint from the other's closed envelope. -/
private theorem separateSeq {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (A B : ℕ → Set X) (C D : Set X)
    (hC : IsClosed C) (hD : IsClosed D)
    (hA : ∀ n, IsClosed (A n)) (hB : ∀ n, IsClosed (B n))
    (hAC : ∀ n, A n ⊆ C) (hBD : ∀ n, B n ⊆ D)
    (haD : ∀ n, Disjoint (A n) D) (hbC : ∀ n, Disjoint (B n) C) :
    ∃ U : Set X, IsOpen U ∧ (∀ n, A n ⊆ U) ∧ ∀ n, Disjoint (closure U) (B n) := by
  classical
  have ha (n : ℕ) : ∃ V : Set X, IsOpen V ∧ A n ⊆ V ∧ closure V ⊆ Dᶜ :=
    normal_exists_closure_subset (hA n) hD.isOpen_compl (disjoint_left.mp (haD n))
  have hb (n : ℕ) : ∃ W : Set X, IsOpen W ∧ B n ⊆ W ∧ closure W ⊆ Cᶜ :=
    normal_exists_closure_subset (hB n) hC.isOpen_compl (disjoint_left.mp (hbC n))
  choose V hVo hAV hVD using ha
  choose W hWo hBW hWC using hb
  let U := ⋃ n, V n \ ⋃ i ∈ Finset.range (n + 1), closure (W i)
  have hUo : IsOpen U := by
    exact isOpen_iUnion fun n => (hVo n).sdiff
      ((Finset.range (n+1)).finite_toSet.isClosed_biUnion fun i _ => isClosed_closure)
  refine ⟨U, hUo, ?_, ?_⟩
  · intro n x hx
    refine mem_iUnion.2 ⟨n, hAV n hx, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro i _ hi
    exact hWC i hi (hAC n hx)
  · intro n
    rw [disjoint_left]
    intro x hx hBx
    let Z := W n \ ⋃ i ∈ Finset.range n, closure (V i)
    have hZo : IsOpen Z := (hWo n).sdiff
      ((Finset.range n).finite_toSet.isClosed_biUnion fun i _ => isClosed_closure)
    have hxZ : x ∈ Z := by
      refine ⟨hBW n hBx, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro i _ hi
      exact hVD i hi (hBD n hBx)
    have hZU : Disjoint Z U := by
      rw [disjoint_left]
      intro y hyZ hyU
      obtain ⟨i, hi, hi'⟩ := mem_iUnion.1 hyU
      by_cases h : i < n
      · exact hyZ.2 (mem_iUnion.2 ⟨i, mem_iUnion.2
          ⟨Finset.mem_range.2 h, subset_closure hi⟩⟩)
      · exact hi' (mem_iUnion.2 ⟨n, mem_iUnion.2
          ⟨Finset.mem_range.2 (by omega), subset_closure hyZ.1⟩⟩)
    have hsub : U ⊆ Zᶜ := fun y hy hz => disjoint_left.mp hZU hz hy
    exact closure_minimal hsub hZo.isClosed_compl hx hxZ

/-- Open rational cuts and the directed distance inequalities that link them. -/
private structure Cuts {X : Type*} [TopologicalSpace X] (d : X → X → ℝ)
    (g h : X → ℝ) (q : ℕ → ℝ) (n : ℕ) where
  opens : Fin n → Set X
  isOpen : ∀ i, IsOpen (opens i)
  lower : ∀ i x y, x ∈ closure (opens i) → g y - q i ≤ d x y
  upper : ∀ i x y, y ∉ opens i → q i - h x ≤ d x y
  pair : ∀ i j x y, x ∈ closure (opens i) → y ∉ opens j → q j - q i ≤ d x y

private theorem addCut {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {d : X → X → ℝ}
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hd : LowerSemicontinuous (fun p : X × X => d p.1 p.2))
    {g h : X → ℝ} (hg : LowerSemicontinuous (-g)) (hh : LowerSemicontinuous h)
    (hgh : ∀ x y, g y - h x ≤ d x y) {q : ℕ → ℝ} {n : ℕ} (c : Cuts d g h q n) :
    ∃ U, IsOpen U ∧
      (∀ x y, x ∈ closure U → g y - q n ≤ d x y) ∧
      (∀ x y, y ∉ U → q n - h x ≤ d x y) ∧
      (∀ i x y, x ∈ closure (c.opens i) → y ∉ U → q n - q i ≤ d x y) ∧
      (∀ j x y, x ∈ closure U → y ∉ c.opens j → q j - q n ≤ d x y) := by
  classical
  let L (t : ℝ) := Fringe d h univ t ∪
    ⋃ i, Fringe d (fun _ => q (i : Fin n)) (closure (c.opens i)) t
  let R (t : ℝ) := Fringe (fun x y => d y x) (-g) univ t ∪
    ⋃ i, Fringe (fun x y => d y x) (fun _ => -q (i : Fin n)) (c.opens i)ᶜ t
  have hdr : LowerSemicontinuous (fun p : X × X => d p.2 p.1) :=
    hd.comp (continuous_snd.prodMk continuous_fst)
  have hL (t : ℝ) : IsClosed (L t) := by
    exact (fringeClosed d hd h hh univ isClosed_univ t).union
      (isClosed_iUnion_of_finite fun i => fringeClosed d hd _ lowerSemicontinuous_const _
        isClosed_closure t)
  have hR (t : ℝ) : IsClosed (R t) := by
    exact (fringeClosed _ hdr _ hg univ isClosed_univ t).union
      (isClosed_iUnion_of_finite fun i => fringeClosed _ hdr _ lowerSemicontinuous_const _
        (c.isOpen i).isClosed_compl t)
  have hLm {s t : ℝ} (hst : s ≤ t) : L s ⊆ L t := by
    rintro z (⟨x, hx, hxz⟩ | hz)
    · exact Or.inl ⟨x, hx, hxz.trans hst⟩
    · obtain ⟨i, x, hx, hxz⟩ := mem_iUnion.1 hz
      exact Or.inr (mem_iUnion.2 ⟨i, x, hx, hxz.trans hst⟩)
  have hRm {s t : ℝ} (hst : s ≤ t) : R s ⊆ R t := by
    rintro z (⟨x, hx, hxz⟩ | hz)
    · exact Or.inl ⟨x, hx, hxz.trans hst⟩
    · obtain ⟨i, x, hx, hxz⟩ := mem_iUnion.1 hz
      exact Or.inr (mem_iUnion.2 ⟨i, x, hx, hxz.trans hst⟩)
  have hLR {s t : ℝ} (hst : s + t < 0) : Disjoint (L s) (R t) := by
    rw [disjoint_left]
    rintro z (⟨x, -, hxz⟩ | hz) (⟨y, -, hyz⟩ | hz')
    · have he := hgh x y
      have ht := htri x z y
      change h x + d x z ≤ s at hxz
      change -g y + d z y ≤ t at hyz
      linarith
    · obtain ⟨j, y, hy, hyz⟩ := mem_iUnion.1 hz'
      have he := c.upper j x y hy
      have ht := htri x z y
      change h x + d x z ≤ s at hxz
      change -q j + d z y ≤ t at hyz
      linarith
    · obtain ⟨i, x, hx, hxz⟩ := mem_iUnion.1 hz
      have he := c.lower i x y hx
      have ht := htri x z y
      change q i + d x z ≤ s at hxz
      change -g y + d z y ≤ t at hyz
      linarith
    · obtain ⟨i, x, hx, hxz⟩ := mem_iUnion.1 hz
      obtain ⟨j, y, hy, hyz⟩ := mem_iUnion.1 hz'
      have he := c.pair i j x y hx hy
      have ht := htri x z y
      change q i + d x z ≤ s at hxz
      change -q j + d z y ≤ t at hyz
      linarith
  obtain ⟨r, hr⟩ := exists_surjective_nat ℚ
  let A (k : ℕ) := if (r k : ℝ) < q n then L (r k) else ∅
  let B (k : ℕ) := if (r k : ℝ) < -q n then R (r k) else ∅
  have hA k : IsClosed (A k) := by unfold A; split <;> first | exact hL _ | exact isClosed_empty
  have hB k : IsClosed (B k) := by unfold B; split <;> first | exact hR _ | exact isClosed_empty
  have hAC k : A k ⊆ L (q n) := by
    unfold A
    split
    · next hk => exact hLm hk.le
    · exact empty_subset _
  have hBD k : B k ⊆ R (-q n) := by
    unfold B
    split
    · next hk => exact hRm hk.le
    · exact empty_subset _
  have haD k : Disjoint (A k) (R (-q n)) := by
    unfold A
    split
    · next hk => exact hLR (by linarith)
    · simp
  have hbC k : Disjoint (B k) (L (q n)) := by
    unfold B
    split
    · next hk => exact (hLR (by linarith) : Disjoint (L (q n)) (R (r k))).symm
    · simp
  obtain ⟨U, hU, hAU, hBU⟩ := separateSeq A B _ _ (hL _) (hR _) hA hB hAC hBD haD hbC
  have hleft {s : ℝ} (hs : s < q n) : L s ⊆ U := by
    obtain ⟨a, ha, hb⟩ := exists_rat_btwn hs
    obtain ⟨k, hk⟩ := hr a
    refine (hLm (t := (a : ℝ)) ha.le).trans ?_
    have h := hAU k
    simpa only [A, hk, if_pos hb] using h
  have hright {t : ℝ} (ht : t < -q n) : Disjoint (closure U) (R t) := by
    obtain ⟨a, ha, hb⟩ := exists_rat_btwn ht
    obtain ⟨k, hk⟩ := hr a
    have h := hBU k
    simp only [B, hk, if_pos hb] at h
    exact h.mono_right (hRm ha.le)
  refine ⟨U, hU, ?_, ?_, ?_, ?_⟩
  · intro x y hx
    by_contra! hxy
    exact disjoint_left.mp (hright (t := -g y + d x y) (by linarith)) hx
      (Or.inl ⟨y, mem_univ _, le_rfl⟩)
  · intro x y hy
    by_contra! hxy
    exact hy (hleft (s := h x + d x y) (by linarith) (Or.inl ⟨x, mem_univ _, le_rfl⟩))
  · intro i x y hx hy
    by_contra! hxy
    exact hy (hleft (s := q i + d x y) (by linarith)
      (Or.inr (mem_iUnion.2 ⟨i, x, hx, le_rfl⟩)))
  · intro j x y hx hy
    by_contra! hxy
    exact disjoint_left.mp (hright (t := -q j + d x y) (by linarith)) hx
      (Or.inr (mem_iUnion.2 ⟨j, y, hy, le_rfl⟩))

private noncomputable def Cuts.extend {X : Type*} [TopologicalSpace X]
    {d : X → X → ℝ} (hn : ∀ x y, 0 ≤ d x y)
    {g h : X → ℝ} {q : ℕ → ℝ} {n : ℕ} (c : Cuts d g h q n)
    (U : Set X) (hU : IsOpen U)
    (hl : ∀ x y, x ∈ closure U → g y - q n ≤ d x y)
    (hu : ∀ x y, y ∉ U → q n - h x ≤ d x y)
    (hp : ∀ i x y, x ∈ closure (c.opens i) → y ∉ U → q n - q i ≤ d x y)
    (hq : ∀ j x y, x ∈ closure U → y ∉ c.opens j → q j - q n ≤ d x y) :
    Cuts d g h q (n + 1) where
  opens := Fin.snoc c.opens U
  isOpen := Fin.lastCases (by simpa using hU) (fun i => by simpa using c.isOpen i)
  lower := Fin.lastCases (by simpa using hl) (fun i => by simpa using c.lower i)
  upper := Fin.lastCases (by simpa using hu) (fun i => by simpa using c.upper i)
  pair := by
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · intro x y _ _
      simpa using hn x y
    · next j => simpa using hq j
    · next i => simpa using hp i
    · next i j => simpa using c.pair i j

/-- Insert a continuous nonexpansive real function between compatible semicontinuous bounds. -/
private theorem interpolate {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {d : X → X → ℝ} (hdiag : ∀ x, d x x = 0) (hn : ∀ x y, 0 ≤ d x y)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hd : LowerSemicontinuous (fun p : X × X => d p.1 p.2))
    {g h : X → ℝ} (hg : LowerSemicontinuous (-g)) (hh : LowerSemicontinuous h)
    (hgh : ∀ x y, g y - h x ≤ d x y) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, g x ≤ f x ∧ f x ≤ h x) ∧
      ∀ x y, f y - f x ≤ d x y := by
  classical
  obtain ⟨r, hr⟩ := exists_surjective_nat ℚ
  let q (i : ℕ) := (r i : ℝ)
  have q_between {a b : ℝ} (hab : a < b) : ∃ i, a < q i ∧ q i < b := by
    obtain ⟨s, ha, hb⟩ := exists_rat_btwn hab
    obtain ⟨i, rfl⟩ := hr s
    exact ⟨i, ha, hb⟩
  let c : (n : ℕ) → Cuts d g h q n := fun n =>
    Nat.rec (motive := Cuts d g h q)
      ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      (fun _ prev =>
        let H := addCut htri hd hg hh hgh prev
        prev.extend hn H.choose H.choose_spec.1 H.choose_spec.2.1
          H.choose_spec.2.2.1 H.choose_spec.2.2.2.1 H.choose_spec.2.2.2.2) n
  let U (i : ℕ) := (c (i + 1)).opens (Fin.last i)
  have hc : ∀ (n : ℕ) (i : Fin n), (c n).opens i = U i := by
    intro n
    induction n with
    | zero => exact fun i => Fin.elim0 i
    | succ n ih =>
      intro i
      cases i using Fin.lastCases with
      | last => rfl
      | cast i =>
        change Fin.snoc (α := fun _ => Set X) (c n).opens _ (Fin.castSucc i) = U i
        rw [Fin.snoc_castSucc, ih]
  have hU i : IsOpen (U i) := (c (i+1)).isOpen (Fin.last i)
  have hL i x y (hx : x ∈ closure (U i)) : g y - q i ≤ d x y :=
    (c (i + 1)).lower (Fin.last i) x y hx
  have hR i x y (hy : y ∉ U i) : q i - h x ≤ d x y :=
    (c (i + 1)).upper (Fin.last i) x y hy
  have hP i j x y (hx : x ∈ closure (U i)) (hy : y ∉ U j) : q j - q i ≤ d x y := by
    let n := max i j + 1
    let a : Fin n := ⟨i, by dsimp [n]; omega⟩
    let b : Fin n := ⟨j, by dsimp [n]; omega⟩
    have ha := (c n).pair a b x y
    rw [hc n a, hc n b] at ha
    exact ha hx hy
  have hmem i x (hx : h x < q i) : x ∈ U i := by
    by_contra hnmem
    have hhx := hR i x x hnmem
    rw [hdiag] at hhx
    linarith
  let S (x : X) : Set ℝ := {t | ∃ i, t = q i ∧ x ∈ U i}
  have hS x : (S x).Nonempty := by
    obtain ⟨i, hi, _⟩ := q_between (a := h x) (b := h x + 1) (by linarith)
    exact ⟨q i, i, rfl, hmem i x hi⟩
  have hlo x t (ht : t ∈ S x) : g x ≤ t := by
    obtain ⟨i, rfl, hi⟩ := ht
    have h := hL i x x (subset_closure hi)
    rw [hdiag] at h
    linarith
  have hbdd x : BddBelow (S x) := ⟨g x, hlo x⟩
  let f x := sInf (S x)
  have hbelow i x (hx : x ∈ U i) : f x ≤ q i := csInf_le (hbdd x) ⟨i, rfl, hx⟩
  have hnot i x (hx : x ∉ U i) : q i ≤ f x := by
    apply le_csInf (hS x)
    rintro _ ⟨j, rfl, hj⟩
    have h := hP j i x x (subset_closure hj) hx
    rw [hdiag] at h
    linarith
  have habove i x (hx : f x < q i) : x ∈ U i := by
    by_contra h
    exact (not_lt_of_ge (hnot i x h)) hx
  have hclosure i x (hx : x ∈ closure (U i)) : f x ≤ q i := by
    by_contra! h
    obtain ⟨j, hj1, hj2⟩ := q_between h
    have hnoj : x ∉ U j := fun hj => (not_lt_of_ge (hbelow j x hj)) hj2
    have hcomp := hP i j x x hx hnoj
    rw [hdiag] at hcomp
    linarith
  have hIio a : IsOpen (f ⁻¹' Iio a) := by
    have heq : f ⁻¹' Iio a = ⋃ i : {i : ℕ // q i < a}, U i := by
      ext x
      change f x < a ↔ _
      constructor
      · intro hx
        obtain ⟨i, hi1, hi2⟩ := q_between hx
        exact mem_iUnion.2 ⟨⟨i, hi2⟩, habove i x hi1⟩
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact (hbelow i x hi).trans_lt i.2
    rw [heq]
    exact isOpen_iUnion (fun i => hU i)
  have hIoi a : IsOpen (f ⁻¹' Ioi a) := by
    have heq : f ⁻¹' Ioi a = ⋃ i : {i : ℕ // a < q i}, (closure (U i))ᶜ := by
      ext x
      change a < f x ↔ _
      constructor
      · intro hx
        obtain ⟨i, hi1, hi2⟩ := q_between hx
        exact mem_iUnion.2 ⟨⟨i, hi1⟩, fun hx' => (not_lt_of_ge (hclosure i x hx')) hi2⟩
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact i.2.trans_le (hnot i x fun h => hi (subset_closure h))
    rw [heq]
    exact isOpen_iUnion fun _ => isClosed_closure.isOpen_compl
  refine ⟨f, ?_, ?_, ?_⟩
  · exact continuous_iff_lower_upperSemicontinuous.2
      ⟨lowerSemicontinuous_iff_isOpen_preimage.2 hIoi,
        upperSemicontinuous_iff_isOpen_preimage.2 hIio⟩
  · intro x
    refine ⟨le_csInf (hS x) (hlo x), ?_⟩
    by_contra! hx
    obtain ⟨i, hi1, hi2⟩ := q_between hx
    exact (not_lt_of_ge (hbelow i x (hmem i x hi1))) hi2
  · intro x y
    by_contra! hxy
    obtain ⟨i, hi1, hi2⟩ := q_between (a := f x) (b := f y - d x y) (by linarith)
    obtain ⟨j, hj1, hj2⟩ := q_between (a := q i + d x y) (b := f y) (by linarith)
    have hx : x ∈ U i := habove i x hi1
    have hy : y ∉ U j := fun h => (not_lt_of_ge (hbelow j y h)) hj2
    have hp := hP i j x y (subset_closure hx) hy
    linarith

end Topometric

open Set Filter Topology
open scoped ENNReal

namespace OMA.S_arxiv_2408_07039

private noncomputable def interval (M : ℝ) : MetricCompact where
  carrier := Icc (0 : ℝ) M
  topology := inferInstance
  compact := isCompact_iff_compactSpace.mp isCompact_Icc
  hausdorff := inferInstance
  distance x y := ENNReal.ofReal (y.1 - x.1)
  self x := by simp
  triangle x y z := by
    calc
      ENNReal.ofReal (z.1 - x.1) =
          ENNReal.ofReal ((y.1 - x.1) + (z.1 - y.1)) := by ring_nf
      _ ≤ _ := ENNReal.ofReal_add_le
  separated x y hx hy := by
    apply Subtype.ext
    exact le_antisymm (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hy))
      (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hx))
  semicon := (ENNReal.continuous_ofReal.comp
    ((continuous_subtype_val.comp continuous_snd).sub
      (continuous_subtype_val.comp continuous_fst))).lowerSemicontinuous

private noncomputable def truncate (X : MetricCompact) (M : ℝ) (x y : X) : ℝ :=
  (min (X.distance x y) (ENNReal.ofReal M)).toReal

private theorem truncFinite (X : MetricCompact) (M : ℝ) (x y : X) :
    min (X.distance x y) (ENNReal.ofReal M) ≠ ∞ :=
  ne_of_lt ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top)

private theorem truncBound {X : MetricCompact} {M : ℝ} (hM : 0 ≤ M) (x y : X) :
    truncate X M x y ≤ M := by
  calc
    _ ≤ (ENNReal.ofReal M).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
    _ = M := ENNReal.toReal_ofReal hM

private theorem truncSemicontinuous (X : MetricCompact) (M : ℝ) :
    LowerSemicontinuous (fun p : X × X => truncate X M p.1 p.2) := by
  have hc : Continuous fun t : ℝ≥0∞ => (min t (ENNReal.ofReal M)).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous
      (continuous_id.min continuous_const)
      (fun _ => ne_of_lt ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top))
  exact hc.comp_lowerSemicontinuous X.semicon
    (fun _ _ h => ENNReal.toReal_mono
      (ne_of_lt ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top))
      (min_le_min_right _ h))

private theorem truncTriangle (X : MetricCompact) {M : ℝ} (hM : 0 ≤ M) (x y z : X) :
    truncate X M x z ≤ truncate X M x y + truncate X M y z := by
  by_cases hxy : ENNReal.ofReal M ≤ X.distance x y
  · have he : truncate X M x y = M := by simp [truncate, min_eq_right hxy, hM]
    rw [he]
    exact (truncBound hM x z).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  by_cases hyz : ENNReal.ofReal M ≤ X.distance y z
  · have he : truncate X M y z = M := by simp [truncate, min_eq_right hyz, hM]
    rw [he]
    exact (truncBound hM x z).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  have ha := lt_of_not_ge hxy
  have hb := lt_of_not_ge hyz
  have hfa := ne_of_lt (ha.trans ENNReal.ofReal_lt_top)
  have hfb := ne_of_lt (hb.trans ENNReal.ofReal_lt_top)
  simp only [truncate, min_eq_left ha.le, min_eq_left hb.le]
  rw [← ENNReal.toReal_add hfa hfb]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfa, hfb⟩)
    ((min_le_left _ _).trans (X.triangle x y z))

private noncomputable def paste {X : Type*} (S : Set X) (f : S → ℝ) (c : ℝ) (x : X) : ℝ := by
  classical
  exact if h : x ∈ S then f ⟨x, h⟩ else c

private theorem pasteSemicontinuous {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClosed S) (f : S → ℝ) (hf : Continuous f) (c : ℝ) (hfc : ∀ x, f x ≤ c) :
    LowerSemicontinuous (paste S f c) := by
  classical
  apply lowerSemicontinuous_iff_isClosed_preimage.2
  intro r
  by_cases h : c ≤ r
  · have he : paste S f c ⁻¹' Iic r = univ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true, paste]
      split
      · exact (hfc _).trans h
      · exact h
    rw [he]
    exact isClosed_univ
  · have he : paste S f c ⁻¹' Iic r = Subtype.val '' (f ⁻¹' Iic r) := by
      ext x
      simp only [mem_preimage, mem_Iic, paste, mem_image]
      by_cases hx : x ∈ S
      · rw [dif_pos hx]
        exact ⟨fun hfx => ⟨⟨x, hx⟩, hfx, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩
      · rw [dif_neg hx]
        exact ⟨fun hx' => (h hx').elim, by rintro ⟨a, _, rfl⟩; exact (hx a.2).elim⟩
    rw [he]
    exact hS.isClosedMap_subtype_val _ (isClosed_Iic.preimage hf)

private theorem intervalInjective {M : ℝ} (hM : 0 ≤ M) :
    ExtensionProperty (interval M) := by
  classical
  intro X S hS f hf hne
  let v (x : S) : ℝ := (f x).1
  have hv : Continuous v := continuous_subtype_val.comp hf
  have hvb (x : S) : v x ∈ Icc 0 M := (f x).2
  let g := -paste S (fun x => -v x) 0
  let h := paste S v M
  have hgl : LowerSemicontinuous (-g) := by
    simpa only [g, neg_neg] using pasteSemicontinuous hS (fun x => -v x) hv.neg 0
      (fun x => neg_nonpos.mpr (hvb x).1)
  have hhl : LowerSemicontinuous h := pasteSemicontinuous hS v hv M (fun x => (hvb x).2)
  have hg x : 0 ≤ g x := by
    simp only [g, Pi.neg_apply, paste]
    split
    · simpa using (hvb _).1
    · simp
  have hh x : h x ≤ M := by
    simp only [h, paste]
    split
    · exact (hvb _).2
    · rfl
  have hcompat x y : g y - h x ≤ truncate X M x y := by
    simp only [g, h, Pi.neg_apply, paste]
    split
    · next hy =>
      split
      · next hx =>
        rw [neg_neg, truncate, ← ENNReal.ofReal_le_iff_le_toReal (truncFinite X M x y)]
        refine le_min (hne ⟨x, hx⟩ ⟨y, hy⟩) ?_
        apply ENNReal.ofReal_le_ofReal
        have h1 := (hvb ⟨y, hy⟩).2
        have h2 := (hvb ⟨x, hx⟩).1
        linarith
      · rw [neg_neg]
        have h1 := (hvb ⟨y, hy⟩).2
        have h2 : 0 ≤ truncate X M x y := ENNReal.toReal_nonneg
        linarith
    · rw [neg_zero]
      split
      · next hx =>
        have h1 := (hvb ⟨x, hx⟩).1
        have h2 : 0 ≤ truncate X M x y := ENNReal.toReal_nonneg
        linarith
      · exact (by linarith : (0 : ℝ) - M ≤ 0).trans ENNReal.toReal_nonneg
  obtain ⟨F, hFc, hbounds, hFne⟩ := Topometric.interpolate
    (d := truncate X M) (by intro x; simp [truncate, X.self])
    (fun _ _ => ENNReal.toReal_nonneg) (truncTriangle X hM) (truncSemicontinuous X M)
    hgl hhl hcompat
  let F' (x : X) : interval M := ⟨F x, (hg x).trans (hbounds x).1, (hbounds x).2.trans (hh x)⟩
  refine ⟨F', ⟨hFc.subtype_mk _, ?_⟩, ?_⟩
  · intro x y
    have hb := (ENNReal.ofReal_le_iff_le_toReal (truncFinite X M x y)).2 (hFne x y)
    exact hb.trans (min_le_left _ _)
  · intro x
    apply Subtype.ext
    have hb := hbounds x
    simp only [g, h, Pi.neg_apply, paste, dif_pos x.property, neg_neg] at hb
    exact le_antisymm hb.2 hb.1

private theorem intervalsDetectDistances : DetectsDistances (fun n : ℕ => interval n) := by
  classical
  intro X x y r hr
  have hxy : x ≠ y := by
    intro e
    subst y
    simp [X.self] at hr
  have hr' : r < ∞ := hr.trans_le le_top
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r < n := by
    simpa [ENNReal.iSup_natCast] using (lt_iSup_iff : r < (⨆ n : ℕ, (n : ℝ≥0∞)) ↔ _).1
      (by simpa [ENNReal.iSup_natCast] using hr')
  let S : Set X := {x, y}
  let m := min (X.distance x y) (n : ℝ≥0∞)
  have hm : m ≠ ∞ := ne_of_lt ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n))
  let f (z : S) : interval n :=
    ⟨if (z : X) = x then 0 else m.toReal, by
      split
      · exact ⟨le_rfl, Nat.cast_nonneg n⟩
      · exact ⟨ENNReal.toReal_nonneg, by
          simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right
            (X.distance x y) (n : ℝ≥0∞))⟩⟩
  have hS : IsClosed S := by
    change IsClosed (insert x {y})
    rw [← singleton_union]
    exact isClosed_singleton.union isClosed_singleton
  have hSc : S.Finite := (finite_singleton _).insert _
  let _ : Finite S := hSc.to_subtype
  have hf : Continuous f := continuous_of_discreteTopology
  have hne (a b : S) : (interval n).distance (f a) (f b) ≤ X.distance a b := by
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    simp only [S, mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [f, interval]
    · simp [f, interval, hxy.symm, ENNReal.ofReal_toReal hm, m]
    · simp [f, interval, hxy.symm, ENNReal.ofReal_eq_zero.mpr
        (neg_nonpos.mpr ENNReal.toReal_nonneg)]
    · simp [f, interval]
  obtain ⟨F, hF, hFext⟩ := intervalInjective (Nat.cast_nonneg n) X S hS f hf hne
  refine ⟨n, F, hF, ?_⟩
  have hx := hFext ⟨x, by simp [S]⟩
  have hy := hFext ⟨y, by simp [S]⟩
  change F x = _ at hx
  change F y = _ at hy
  rw [hx, hy]
  simpa [f, interval, hxy.symm, ENNReal.ofReal_toReal hm, m] using lt_min hr hn

end OMA.S_arxiv_2408_07039

open OMA.S_arxiv_2408_07039 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_07039.main := by
  exact ⟨ℕ, fun n => interval n, fun n => intervalInjective (Nat.cast_nonneg n),
    intervalsDetectDistances⟩
