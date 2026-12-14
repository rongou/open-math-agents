import OMAReductions.R_mo_200568_R1
import Mathlib.Order.Interval.Set.Nat

-- Source: reductions/mo-200568.R1.lean
-- Exchanging the factors inverts the permutation. The marked points and the
-- additional composition fixed points are separately invariant. A lone
-- additional point is therefore a common fixed point.

namespace OMA.R_mo_200568_R1_H2_R2

open Set
open OMA.S_mo_200568 (fixComp)

private def unit : Set ℝ := Icc 0 1
private def forward : List ℕ := [3,4,5,2,1]
private def backward : List ℕ := [5,4,1,2,3]

private def Placement (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 5 → x j ∈ unit ∧
    f (x j) = x (forward.getD (j-1) 0) ∧ g (x j) = x (backward.getD (j-1) 0)

private def Signs (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ i, 1 ≤ i → i < 5 → ∀ t ∈ Icc (x i) (x (i+1)),
    if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) ∧
  (∀ t ∈ Icc 0 (x 1), t ≤ f (g t)) ∧ (∀ t ∈ Icc (x 5) 1, f (g t) ≤ t)

private def Common (f g : ℝ → ℝ) : Prop := ∃ t ∈ unit, f t = t ∧ g t = t

private def marked (x : ℕ → ℝ) : Set ℝ := x '' Icc 1 5

private def extra (f g : ℝ → ℝ) (x : ℕ → ℝ) : Set ℝ := fixComp f g \ marked x

private lemma inverseReads (j : ℕ) (h1 : 1 ≤ j) (h5 : j ≤ 5) :
    forward.idxOf j + 1 = backward.getD (j-1) 0 ∧
    backward.idxOf j + 1 = forward.getD (j-1) 0 := by
  interval_cases j <;> decide

private lemma backwardRange (j : ℕ) (h1 : 1 ≤ j) (h5 : j ≤ 5) :
    backward.getD (j-1) 0 ∈ Icc (1 : ℕ) 5 := by
  interval_cases j <;> decide

private lemma compositeRank (j : ℕ) (h1 : 1 ≤ j) (h5 : j ≤ 5) :
    forward.getD (backward.getD (j-1) 0 - 1) 0 = j := by
  interval_cases j <;> decide

private lemma markedFixed {f g : ℝ → ℝ} {x : ℕ → ℝ} (hx : Placement f g x) :
    marked x ⊆ fixComp f g := by
  rintro t ⟨j, hj, rfl⟩
  have h := hx j hj.1 hj.2
  have hb := backwardRange j hj.1 hj.2
  change x j ∈ unit ∧ f (g (x j)) = x j
  refine ⟨h.1, ?_⟩
  rw [h.2.2, (hx _ hb.1 hb.2).2.1, compositeRank j hj.1 hj.2]

private lemma preserveExtra {f g : ℝ → ℝ} {x : ℕ → ℝ} (hx : Placement f g x)
    (mf : MapsTo f unit unit) (comm : ∀ t ∈ unit, f (g t) = g (f t)) :
    MapsTo f (extra f g x) (extra f g x) := by
  intro t ht
  obtain ⟨⟨hu, hfix⟩, hnot⟩ := ht
  change f t ∈ fixComp f g ∧ f t ∉ marked x
  constructor
  · refine ⟨mf hu, ?_⟩
    rw [← comm t hu, hfix]
  · rintro ⟨j, hj, heq⟩
    have hb := backwardRange j hj.1 hj.2
    have hgt : g (f t) = t := (comm t hu).symm.trans hfix
    apply hnot
    exact ⟨backward.getD (j-1) 0, hb, ((hx j hj.1 hj.2).2.2.symm.trans
      ((congrArg g heq).trans hgt))⟩

private lemma swapFixed {f g : ℝ → ℝ} (comm : ∀ t ∈ unit, f (g t) = g (f t)) :
    fixComp f g = fixComp g f := by
  ext t
  change (t ∈ unit ∧ f (g t) = t) ↔ (t ∈ unit ∧ g (f t) = t)
  exact ⟨fun h => ⟨h.1, (comm t h.1).symm.trans h.2⟩,
    fun h => ⟨h.1, (comm t h.1).trans h.2⟩⟩

private lemma swapSigns {f g : ℝ → ℝ} {x : ℕ → ℝ}
    (hx : ∀ j, 1 ≤ j → j ≤ 5 → x j ∈ unit)
    (comm : ∀ t ∈ unit, f (g t) = g (f t)) (hs : Signs f g x) : Signs g f x := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hn t ht
    have hu : t ∈ unit :=
      Icc_subset_Icc (hx i hi hn.le).1 (hx (i+1) (by omega) (by omega)).2 ht
    rw [← comm t hu]
    exact hs.1 i hi hn t ht
  · intro t ht
    have hu : t ∈ unit := ⟨ht.1, ht.2.trans (hx 1 (by decide) (by decide)).2⟩
    rw [← comm t hu]
    exact hs.2.1 t ht
  · intro t ht
    have hu : t ∈ unit := ⟨(hx 5 (by decide) (by decide)).1.trans ht.1, ht.2⟩
    rw [← comm t hu]
    exact hs.2.2 t ht

private def Refined (C : (ℝ → ℝ) → (ℝ → ℝ) → (ℕ → ℝ) → Prop) : Prop :=
  ∀ f g : ℝ → ℝ, ContinuousOn f unit → ContinuousOn g unit →
    MapsTo f unit unit → MapsTo g unit unit →
    (∀ t ∈ unit, f (g t) = g (f t)) → (fixComp f g).Finite → (fixComp f g).ncard ≤ 10 →
    ∀ x : ℕ → ℝ, StrictMono x → Placement f g x → Signs f g x → C f g x → Common f g

def H1 : Prop := Refined (fun f g x => fixComp f g = marked x)

def H2 : Prop := Refined (fun f g x =>
  2 ≤ (extra f g x).ncard ∧ (extra f g x).ncard ≤ 5 ∧
    MapsTo f (extra f g x) (extra f g x))

theorem main : H1 → H2 → OMA.R_mo_200568_R1.H2 := by
  intro h1 h2
  have canon : ∀ f g : ℝ → ℝ, ContinuousOn f unit → ContinuousOn g unit →
      MapsTo f unit unit → MapsTo g unit unit →
      (∀ t ∈ unit, f (g t) = g (f t)) → (fixComp f g).Finite → (fixComp f g).ncard ≤ 10 →
      ∀ x : ℕ → ℝ, StrictMono x → Placement f g x → Signs f g x → Common f g := by
    intro f g cf cg mf mg comm hfin hcap x hx hp hs
    have hmarked := markedFixed hp
    have hmap := preserveExtra hp mf comm
    have hcard : (marked x).ncard = 5 := by
      rw [marked, Set.ncard_image_of_injective _ hx.injective, Set.ncard_Icc_nat]
    have htotal : (extra f g x).ncard + 5 = (fixComp f g).ncard := by
      simpa only [extra, hcard] using Set.ncard_sdiff_add_ncard_of_subset hmarked hfin
    by_cases hzero : (extra f g x).ncard = 0
    · have hex : extra f g x = ∅ := (Set.ncard_eq_zero (hfin.subset Set.sdiff_subset)).mp hzero
      apply h1 f g cf cg mf mg comm hfin hcap x hx hp hs
      refine Set.Subset.antisymm ?_ hmarked
      intro t ht
      by_contra hn
      have hm : t ∈ extra f g x := ⟨ht, hn⟩
      rw [hex] at hm
      exact hm
    · by_cases hone : (extra f g x).ncard = 1
      · obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp hone
        have hm : t ∈ extra f g x := by rw [ht]; simp
        have hft : f t ∈ extra f g x := hmap hm
        rw [ht] at hft
        have hf : f t = t := Set.mem_singleton_iff.mp hft
        obtain ⟨hu, he⟩ := hm.1
        have hg : g t = t := by
          rw [comm t hu, hf] at he
          exact he
        exact ⟨t, hu, hf, hg⟩
      · exact h2 f g cf cg mf mg comm hfin hcap x hx hp hs ⟨by omega, by omega, hmap⟩
  intro f g cf cg mf mg comm hfin hcap w hw x hx data hs hl hr
  change w ∈ [forward, backward] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · have hp : Placement f g x := by
      intro j ha hb
      obtain ⟨hu, hf, hg⟩ := data j ha hb
      exact ⟨hu, hf, (inverseReads j ha hb).1 ▸ hg⟩
    exact canon f g cf cg mf mg comm hfin hcap x hx hp ⟨hs, hl, hr⟩
  · have hp : Placement g f x := by
      intro j ha hb
      obtain ⟨hu, hf, hg⟩ := data j ha hb
      exact ⟨hu, (inverseReads j ha hb).2 ▸ hg, hf⟩
    have he := swapFixed comm
    obtain ⟨t, ht, hg, hf⟩ := canon g f cg cf mg mf
      (fun t ht => (comm t ht).symm) (he ▸ hfin)
      (by rwa [← he]) x hx hp
      (swapSigns (fun j ha hb => (data j ha hb).1) comm ⟨hs, hl, hr⟩)
    exact ⟨t, ht, hf, hg⟩

end OMA.R_mo_200568_R1_H2_R2
