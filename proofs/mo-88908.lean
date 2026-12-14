import OMAStatements.S_mo_88908

-- Problem: adic periodic approximation of a dynamical system
-- Upstream: formal-conjectures statements/mo-88908.lean:0 (declaration OMA.S_mo_88908.main)
-- Credit: @magician-blue (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Part 1 is Rokhlin's lemma in the uniform topology: for `h = n + 1`, a set `F` of small positive
measure gives (via first backward hitting times of `F`) a base `B` whose levels `T^l B`, `l < h`,
are pairwise disjoint and cover all but `h * μ F` of the space. The map that shifts the tower
cyclically and fixes everything else has periods `1 = C(n+1,0)` and `n + 1 = C(n+1,1)` only, and
differs from `T` on a set of measure at most `2 / (n + 1)`.
Part 2: on two atoms a bijection of period `C(n+1,k)` with `n ≥ 2` is the identity.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MO88908

open OMA.S_mo_88908 Function

section General
variable {X : Type*} [MeasurableSpace X]

/-- A map that agrees, on the preimage of each piece of a countable measurable partition,
with a measure-preserving map, is measure preserving. -/
lemma mp_of_pieces {μ : Measure X} {Q : X → X} (hQ : Measurable Q)
    {ι : Type*} [Countable ι] (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Disjoint on C)) (hcov : ∀ x, ∃ i, x ∈ C i)
    (g : ι → X → X) (hg : ∀ i, MeasurePreserving (g i) μ μ)
    (hQg : ∀ i x, (Q x ∈ C i ∨ g i x ∈ C i) → Q x = g i x) :
    MeasurePreserving Q μ μ := by
  refine ⟨hQ, Measure.ext fun A hA => ?_⟩
  have hA' : A = ⋃ i, A ∩ C i := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx => (hcov x).imp fun i hi => ⟨hx, hi⟩, fun ⟨_, hx, _⟩ => hx⟩
  have key : ∀ i, Q ⁻¹' (A ∩ C i) = g i ⁻¹' (A ∩ C i) := by
    intro i; ext x; simp only [Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩; rw [← hQg i x (Or.inl h2)]; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; rw [hQg i x (Or.inr h2)]; exact ⟨h1, h2⟩
  have hd : Pairwise (Disjoint on fun i => A ∩ C i) := fun i j hij =>
    (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
  rw [Measure.map_apply hQ hA]
  calc μ (Q ⁻¹' A) = μ (⋃ i, Q ⁻¹' (A ∩ C i)) := by rw [← Set.preimage_iUnion, ← hA']
    _ = ∑' i, μ (Q ⁻¹' (A ∩ C i)) :=
        measure_iUnion (fun i j hij => Disjoint.preimage Q (hd hij))
          (fun i => hQ (hA.inter (hC i)))
    _ = ∑' i, μ (A ∩ C i) := by
        congr 1; ext i
        rw [key i, (hg i).measure_preimage (hA.inter (hC i)).nullMeasurableSet]
    _ = μ (⋃ i, A ∩ C i) := (measure_iUnion hd (fun i => hA.inter (hC i))).symm
    _ = μ A := by rw [← hA']

/-- level `l` of the tower over `B` -/
def lvl (T : X ≃ᵐ X) (B : Set X) (l : ℕ) : Set X := (⇑T.symm)^[l] ⁻¹' B

lemma lvl_zero (T : X ≃ᵐ X) (B : Set X) : lvl T B 0 = B := rfl

lemma symm_iter_iter (T : X ≃ᵐ X) (l : ℕ) (y : X) : (⇑T.symm)^[l] ((⇑T)^[l] y) = y :=
  (Function.LeftInverse.iterate (fun z => T.symm_apply_apply z) l) y

lemma iter_symm_iter (T : X ≃ᵐ X) (l : ℕ) (y : X) : (⇑T)^[l] ((⇑T.symm)^[l] y) = y :=
  (Function.LeftInverse.iterate (fun z => T.apply_symm_apply z) l) y

lemma mem_lvl_succ_apply (T : X ≃ᵐ X) (B : Set X) (l : ℕ) (x : X) :
    T x ∈ lvl T B (l+1) ↔ x ∈ lvl T B l := by
  simp only [lvl, Set.mem_preimage, Function.iterate_succ_apply, MeasurableEquiv.symm_apply_apply]

lemma mem_lvl_succ (T : X ≃ᵐ X) (B : Set X) (l : ℕ) (x : X) :
    x ∈ lvl T B (l+1) ↔ T.symm x ∈ lvl T B l := by
  simp only [lvl, Set.mem_preimage, Function.iterate_succ_apply]

lemma iter_mem_lvl (T : X ≃ᵐ X) {B : Set X} {y : X} (hy : y ∈ B) (l : ℕ) :
    (⇑T)^[l] y ∈ lvl T B l := by
  simp only [lvl, Set.mem_preimage, symm_iter_iter]; exact hy

lemma measurableSet_lvl (T : X ≃ᵐ X) {B : Set X} (hB : MeasurableSet B) (l : ℕ) :
    MeasurableSet (lvl T B l) :=
  (T.symm.measurable.iterate l) hB

open Classical in
noncomputable def tf (T : X ≃ᵐ X) (B : Set X) (h : ℕ) (x : X) : X :=
  if x ∈ lvl T B (h-1) then (⇑T.symm)^[h-1] x
  else if ∃ l, l + 1 < h ∧ x ∈ lvl T B l then T x else x

open Classical in
noncomputable def ti (T : X ≃ᵐ X) (B : Set X) (h : ℕ) (x : X) : X :=
  if x ∈ B then (⇑T)^[h-1] x
  else if ∃ l, 0 < l ∧ l < h ∧ x ∈ lvl T B l then T.symm x else x

lemma measurable_tf (T : X ≃ᵐ X) {B : Set X} (hB : MeasurableSet B) (h : ℕ) :
    Measurable (tf T B h) := by
  unfold tf
  refine Measurable.ite (measurableSet_lvl T hB _) (T.symm.measurable.iterate _)
    (Measurable.ite ?_ T.measurable measurable_id)
  have : {a | ∃ l, l + 1 < h ∧ a ∈ lvl T B l} = ⋃ l, ⋃ (_ : l + 1 < h), lvl T B l := by
    ext; simp
  rw [this]
  exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => measurableSet_lvl T hB l

lemma measurable_ti (T : X ≃ᵐ X) {B : Set X} (hB : MeasurableSet B) (h : ℕ) :
    Measurable (ti T B h) := by
  unfold ti
  refine Measurable.ite hB (T.measurable.iterate _)
    (Measurable.ite ?_ T.symm.measurable measurable_id)
  have : {a | ∃ l, 0 < l ∧ l < h ∧ a ∈ lvl T B l} = ⋃ l, ⋃ (_ : 0 < l ∧ l < h), lvl T B l := by
    ext; simp [and_assoc]
  rw [this]
  exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => measurableSet_lvl T hB l

section Tower
variable {T : X ≃ᵐ X} {B : Set X} {h : ℕ}
  (hD : ∀ x i j, i < h → j < h → x ∈ lvl T B i → x ∈ lvl T B j → i = j)

include hD in
lemma tf_mid {x : X} {l : ℕ} (hl : l + 1 < h) (hx : x ∈ lvl T B l) : tf T B h x = T x := by
  have : x ∉ lvl T B (h-1) := fun h' => by
    have := hD x l (h-1) (by omega) (by omega) hx h'; omega
  unfold tf; rw [if_neg this, if_pos ⟨l, hl, hx⟩]

lemma tf_top {x : X} (hx : x ∈ lvl T B (h-1)) : tf T B h x = (⇑T.symm)^[h-1] x := by
  unfold tf; rw [if_pos hx]

lemma tf_off (hh : 1 ≤ h) {x : X} (hx : ∀ l < h, x ∉ lvl T B l) : tf T B h x = x := by
  have h1 : x ∉ lvl T B (h-1) := hx _ (by omega)
  have h2 : ¬ ∃ l, l + 1 < h ∧ x ∈ lvl T B l := fun ⟨l, hl, hx'⟩ => hx l (by omega) hx'
  unfold tf; rw [if_neg h1, if_neg h2]

include hD in
lemma ti_mid {x : X} {l : ℕ} (hl0 : 0 < l) (hl : l < h) (hx : x ∈ lvl T B l) :
    ti T B h x = T.symm x := by
  have : x ∉ B := fun h' => by have := hD x 0 l (by omega) hl h' hx; omega
  unfold ti; rw [if_neg this, if_pos ⟨l, hl0, hl, hx⟩]

lemma ti_bot {x : X} (hx : x ∈ B) : ti T B h x = (⇑T)^[h-1] x := by
  unfold ti; rw [if_pos hx]

lemma ti_off (hh : 1 ≤ h) {x : X} (hx : ∀ l < h, x ∉ lvl T B l) : ti T B h x = x := by
  have h1 : x ∉ B := hx 0 (by omega)
  have h2 : ¬ ∃ l, 0 < l ∧ l < h ∧ x ∈ lvl T B l := fun ⟨l, _, hl, hx'⟩ => hx l hl hx'
  unfold ti; rw [if_neg h1, if_neg h2]

lemma tri (hh : 1 ≤ h) (x : X) :
    (∃ l, l + 1 < h ∧ x ∈ lvl T B l) ∨ x ∈ lvl T B (h-1) ∨ (∀ l < h, x ∉ lvl T B l) := by
  by_cases hx : ∃ l < h, x ∈ lvl T B l
  · obtain ⟨l, hl, hx⟩ := hx
    rcases Nat.lt_or_ge (l+1) h with h1 | h1
    · exact Or.inl ⟨l, h1, hx⟩
    · have : l = h - 1 := by omega
      subst this; exact Or.inr (Or.inl hx)
  · push_neg at hx; exact Or.inr (Or.inr hx)

include hD in
lemma ti_tf (hh : 1 ≤ h) (x : X) : ti T B h (tf T B h x) = x := by
  rcases tri hh x with ⟨l, hl, hx⟩ | hx | hx
  · rw [tf_mid hD hl hx, ti_mid hD (by omega : 0 < l+1) hl ((mem_lvl_succ_apply T B l x).2 hx),
      T.symm_apply_apply]
  · rw [tf_top hx, ti_bot (show (⇑T.symm)^[h-1] x ∈ B from hx), iter_symm_iter]
  · rw [tf_off hh hx, ti_off hh hx]

include hD in
lemma tf_ti (hh : 1 ≤ h) (x : X) : tf T B h (ti T B h x) = x := by
  by_cases hB : x ∈ B
  · rw [ti_bot hB, tf_top (iter_mem_lvl T hB (h-1)), symm_iter_iter]
  by_cases hm : ∃ l, 0 < l ∧ l < h ∧ x ∈ lvl T B l
  · obtain ⟨l, hl0, hl, hx⟩ := hm
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [ti_mid hD hl0 hl hx, tf_mid hD hl ((mem_lvl_succ T B l' x).1 hx), T.apply_symm_apply]
  · have hoff : ∀ l < h, x ∉ lvl T B l := by
      intro l hl hx
      rcases Nat.eq_zero_or_pos l with rfl | hl0
      · exact hB hx
      · exact hm ⟨l, hl0, hl, hx⟩
    rw [ti_off hh hoff, tf_off hh hoff]

/-- The tower map as a measurable equivalence. -/
noncomputable def towerEquiv (hB : MeasurableSet B) (hh : 1 ≤ h) : X ≃ᵐ X where
  toFun := tf T B h
  invFun := ti T B h
  left_inv := ti_tf hD hh
  right_inv := tf_ti hD hh
  measurable_toFun := measurable_tf T hB h
  measurable_invFun := measurable_ti T hB h

lemma towerEquiv_apply (hB : MeasurableSet B) (hh : 1 ≤ h) (x : X) :
    towerEquiv hD hB hh x = tf T B h x := rfl

include hD in
lemma tf_iter_base (hh : 1 ≤ h) {y : X} (hy : y ∈ B) :
    ∀ j, j < h → (tf T B h)^[j] y = (⇑T)^[j] y := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), tf_mid hD hj (iter_mem_lvl T hy j),
      ← Function.iterate_succ_apply' (⇑T)]

include hD in
lemma minimalPeriod_base (hh : 1 ≤ h) {y : X} (hy : y ∈ B) :
    minimalPeriod (tf T B h) y = h := by
  have hper : IsPeriodicPt (tf T B h) h y := by
    have h1 : (tf T B h)^[(h-1)+1] y = y := by
      rw [Function.iterate_succ_apply', tf_iter_base hD hh hy (h-1) (by omega),
        tf_top (iter_mem_lvl T hy (h-1)), symm_iter_iter]
    rwa [Nat.sub_add_cancel hh] at h1
  have hpos := hper.minimalPeriod_pos (by omega)
  have hle := hper.minimalPeriod_le (by omega)
  by_contra hne
  have hlt : minimalPeriod (tf T B h) y < h := lt_of_le_of_ne hle hne
  have h1 : (tf T B h)^[minimalPeriod (tf T B h) y] y = y := isPeriodicPt_minimalPeriod _ _
  rw [tf_iter_base hD hh hy _ hlt] at h1
  have h2 := iter_mem_lvl T hy (minimalPeriod (tf T B h) y)
  rw [h1] at h2
  have := hD y 0 _ (by omega) hlt hy h2
  omega

include hD in
lemma minimalPeriod_tf (hh : 1 ≤ h) (x : X) :
    minimalPeriod (tf T B h) x = 1 ∨ minimalPeriod (tf T B h) x = h := by
  by_cases hx : ∃ l < h, x ∈ lvl T B l
  · obtain ⟨l, hl, hx⟩ := hx
    right
    have hy : (⇑T.symm)^[l] x ∈ B := hx
    have hxe : x = (tf T B h)^[l] ((⇑T.symm)^[l] x) := by
      rw [tf_iter_base hD hh hy l hl, iter_symm_iter]
    have hper : (⇑T.symm)^[l] x ∈ periodicPts (tf T B h) :=
      minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [minimalPeriod_base hD hh hy]; omega)
    rw [hxe, minimalPeriod_apply_iterate hper, minimalPeriod_base hD hh hy]
  · push_neg at hx
    left
    exact minimalPeriod_eq_one_iff_isFixedPt.2 (tf_off hh hx)

include hD in
lemma tf_ne_subset (hh : 1 ≤ h) :
    {x | tf T B h x ≠ T x} ⊆ lvl T B (h-1) ∪ {x | ∀ l < h, x ∉ lvl T B l} := by
  intro x hx
  rcases tri hh x with ⟨l, hl, hx'⟩ | hx' | hx'
  · exact absurd (tf_mid hD hl hx') hx
  · exact Or.inl hx'
  · exact Or.inr hx'

include hD in
lemma mp_tf (μ : Measure X) (hT : MeasurePreserving T μ μ) (hB : MeasurableSet B) (hh : 1 ≤ h) :
    MeasurePreserving (tf T B h) μ μ := by
  classical
  let C : Option (Fin h) → Set X := fun i => match i with
    | none => {x | ∀ l < h, x ∉ lvl T B l}
    | some l => lvl T B l
  let g : Option (Fin h) → X → X := fun i => match i with
    | none => id
    | some l => if (l : ℕ) = 0 then (⇑T.symm)^[h-1] else T
  refine mp_of_pieces (measurable_tf T hB h) C ?_ ?_ ?_ g ?_ ?_
  · rintro (_ | l)
    · have : {x | ∀ l < h, x ∉ lvl T B l} = ⋂ l, ⋂ (_ : l < h), (lvl T B l)ᶜ := by
        ext; simp
      show MeasurableSet {x | ∀ l < h, x ∉ lvl T B l}
      rw [this]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
        (measurableSet_lvl T hB l).compl
    · exact measurableSet_lvl T hB l
  · rintro (_ | a) (_ | b) hab
    · exact absurd rfl hab
    · exact Set.disjoint_left.2 fun x hx hx' => hx b b.2 hx'
    · exact Set.disjoint_left.2 fun x hx hx' => hx' a a.2 hx
    · refine Set.disjoint_left.2 fun x hx hx' => hab ?_
      have := hD x a b a.2 b.2 hx hx'
      simp [Fin.ext_iff, this]
  · intro x
    by_cases hx : ∃ l < h, x ∈ lvl T B l
    · obtain ⟨l, hl, hx⟩ := hx; exact ⟨some ⟨l, hl⟩, hx⟩
    · push_neg at hx; exact ⟨none, hx⟩
  · rintro (_ | l)
    · exact MeasurePreserving.id μ
    · show MeasurePreserving (if (l : ℕ) = 0 then (⇑T.symm)^[h-1] else T) μ μ
      split_ifs
      · exact (hT.symm T).iterate _
      · exact hT
  · rintro (_ | ⟨l, hl⟩) x hx
    · -- none
      show tf T B h x = x
      rcases tri hh x with ⟨l', hl', hx'⟩ | hx' | hx'
      · exfalso
        rcases hx with hx | hx
        · rw [tf_mid hD hl' hx'] at hx
          exact hx (l'+1) hl' ((mem_lvl_succ_apply T B l' x).2 hx')
        · exact hx (l') (by omega) hx'
      · exfalso
        rcases hx with hx | hx
        · rw [tf_top hx'] at hx; exact hx 0 hh hx'
        · exact hx (h-1) (by omega) hx'
      · exact tf_off hh hx'
    · show tf T B h x = (if l = 0 then (⇑T.symm)^[h-1] else ⇑T) x
      rcases Nat.eq_zero_or_pos l with rfl | hl0
      · simp only [if_true]
        rcases hx with hx | hx
        · rcases tri hh x with ⟨l', hl', hx'⟩ | hx' | hx'
          · exfalso
            change tf T B h x ∈ lvl T B 0 at hx
            rw [tf_mid hD hl' hx'] at hx
            have := hD _ 0 (l'+1) (by omega) hl' hx ((mem_lvl_succ_apply T B l' x).2 hx')
            omega
          · exact tf_top hx'
          · exfalso
            change tf T B h x ∈ lvl T B 0 at hx
            rw [tf_off hh hx'] at hx; exact hx' 0 hh hx
        · exact tf_top hx
      · rw [if_neg (by omega)]
        obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
        rcases hx with hx | hx
        · change tf T B h x ∈ lvl T B (l'+1) at hx
          rcases tri hh x with ⟨l'', hl'', hx'⟩ | hx' | hx'
          · exact tf_mid hD hl'' hx'
          · exfalso
            rw [tf_top hx'] at hx
            have := hD _ 0 (l'+1) (by omega) hl hx' hx
            omega
          · exfalso
            rw [tf_off hh hx'] at hx; exact hx' _ hl hx
        · change T x ∈ lvl T B (l'+1) at hx
          exact tf_mid hD hl ((mem_lvl_succ_apply T B l' x).1 hx)

end Tower

section Rokhlin

/-- first backward hit of `F` at time `k` -/
def firstHit (T : X ≃ᵐ X) (F : Set X) (k : ℕ) : Set X :=
  {y | (⇑T.symm)^[k] y ∈ F ∧ ∀ i < k, (⇑T.symm)^[i] y ∉ F}

def noHitAhead (T : X ≃ᵐ X) (F : Set X) (h : ℕ) : Set X :=
  {y | ∀ j, 1 ≤ j → j < h → (⇑T)^[j] y ∉ F}

def rbase (T : X ≃ᵐ X) (F : Set X) (h : ℕ) : Set X :=
  (⋃ q, firstHit T F (q * h)) ∩ noHitAhead T F h

variable {T : X ≃ᵐ X} {F : Set X}

lemma measurableSet_rbase (hF : MeasurableSet F) (h : ℕ) : MeasurableSet (rbase T F h) := by
  have h1 : ∀ k, MeasurableSet (firstHit T F k) := by
    intro k
    have : firstHit T F k = (⇑T.symm)^[k] ⁻¹' F ∩ ⋂ i, ⋂ (_ : i < k), ((⇑T.symm)^[i] ⁻¹' F)ᶜ := by
      ext; simp [firstHit]
    rw [this]
    exact ((T.symm.measurable.iterate k) hF).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => ((T.symm.measurable.iterate i) hF).compl)
  have h2 : MeasurableSet (noHitAhead T F h) := by
    have : noHitAhead T F h = ⋂ j, ⋂ (_ : 1 ≤ j), ⋂ (_ : j < h), ((⇑T)^[j] ⁻¹' F)ᶜ := by
      ext; simp [noHitAhead]
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => ((T.measurable.iterate j) hF).compl
  exact (MeasurableSet.iUnion fun q => h1 _).inter h2

lemma firstHit_unique {y : X} {k k' : ℕ} (hk : y ∈ firstHit T F k) (hk' : y ∈ firstHit T F k') :
    k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · exact absurd hk.1 (hk'.2 k h)
  · exact h
  · exact absurd hk'.1 (hk.2 k' h)

lemma firstHit_step {y : X} {k : ℕ} (hy : y ∈ firstHit T F k) (hTy : T y ∉ F) :
    T y ∈ firstHit T F (k+1) := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Function.iterate_succ_apply, T.symm_apply_apply]; exact hy.1
  · rcases i with _ | i
    · exact hTy
    · rw [Function.iterate_succ_apply, T.symm_apply_apply]; exact hy.2 i (by omega)

lemma firstHit_iter {h : ℕ} {y : X} {k : ℕ} (hy : y ∈ firstHit T F k) (hy' : y ∈ noHitAhead T F h) :
    ∀ d, d < h → (⇑T)^[d] y ∈ firstHit T F (k + d) := by
  intro d
  induction d with
  | zero => intro _; exact hy
  | succ d ih =>
    intro hd
    have := firstHit_step (ih (by omega)) (by
      rw [← Function.iterate_succ_apply' (⇑T)]; exact hy' (d+1) (by omega) hd)
    rw [← Function.iterate_succ_apply' (⇑T)] at this
    exact this

lemma mod_aux {a b d h : ℕ} (hd : d < h) (e : a * h = b * h + d) : d = 0 := by
  rcases Nat.lt_or_ge a (b+1) with hab | hab
  · have : a * h ≤ b * h := Nat.mul_le_mul_right h (by omega)
    omega
  · have : (b+1) * h ≤ a * h := Nat.mul_le_mul_right h hab
    rw [Nat.succ_mul] at this
    omega

lemma rbase_disj (h : ℕ) :
    ∀ x i j, i < h → j < h → x ∈ lvl T (rbase T F h) i → x ∈ lvl T (rbase T F h) j → i = j := by
  suffices H : ∀ x i j, i ≤ j → j < h → x ∈ lvl T (rbase T F h) i →
      x ∈ lvl T (rbase T F h) j → i = j by
    intro x i j hi hj hxi hxj
    rcases le_total i j with hij | hij
    · exact H x i j hij hj hxi hxj
    · exact (H x j i hij hi hxj hxi).symm
  intro x i j hij hj hxi hxj
  obtain ⟨hyi, -⟩ := hxi
  obtain ⟨hyj, hyj'⟩ := hxj
  obtain ⟨qi, hqi⟩ := Set.mem_iUnion.1 hyi
  obtain ⟨qj, hqj⟩ := Set.mem_iUnion.1 hyj
  have e : (⇑T)^[j - i] ((⇑T.symm)^[j] x) = (⇑T.symm)^[i] x := by
    have : (⇑T.symm)^[j] x = (⇑T.symm)^[j - i] ((⇑T.symm)^[i] x) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij]
    rw [this, iter_symm_iter]
  have := firstHit_iter hqj hyj' (j - i) (by omega)
  rw [e] at this
  have := firstHit_unique hqi this
  have := mod_aux (by omega : j - i < h) this
  omega

lemma rbase_cover (h : ℕ) (hh : 1 ≤ h) {z : X} (hz : ∃ i, (⇑T.symm)^[i] z ∈ F)
    (hz' : ∀ j, 1 ≤ j → j < h → (⇑T)^[j] z ∉ F) : ∃ l < h, z ∈ lvl T (rbase T F h) l := by
  classical
  set i := Nat.find hz with hi
  have hspec : (⇑T.symm)^[i] z ∈ F := Nat.find_spec hz
  have hmin : ∀ i' < i, (⇑T.symm)^[i'] z ∉ F := fun i' hi' => Nat.find_min hz hi'
  refine ⟨i % h, Nat.mod_lt _ (by omega), ?_⟩
  have hdm : i / h * h + i % h = i := Nat.div_add_mod' i h
  refine ⟨Set.mem_iUnion.2 ⟨i / h, ?_, ?_⟩, ?_⟩
  · rw [← Function.iterate_add_apply, hdm]; exact hspec
  · intro i' hi'
    rw [← Function.iterate_add_apply]; exact hmin _ (by omega)
  · intro j hj1 hjh
    rcases Nat.lt_or_ge (i % h) j with hjl | hjl
    · have : (⇑T)^[j] ((⇑T.symm)^[i % h] z) = (⇑T)^[j - i % h] z := by
        have e : j = (j - i % h) + i % h := by omega
        conv_lhs => rw [e, Function.iterate_add_apply, iter_symm_iter]
      rw [this]
      exact hz' _ (by omega) (by omega)
    · have : (⇑T)^[j] ((⇑T.symm)^[i % h] z) = (⇑T.symm)^[i % h - j] z := by
        have e : i % h = j + (i % h - j) := by omega
        conv_lhs => rw [e, Function.iterate_add_apply, iter_symm_iter]
      rw [this]; exact hmin _ (by have := Nat.mod_le i h; omega)

end Rokhlin

lemma exists_small {μ : Measure X} [IsProbabilityMeasure μ] (hA : Atomless μ) (k : ℕ) :
    ∃ F, MeasurableSet F ∧ 0 < μ F ∧ μ F * k ≤ 1 := by
  have key : ∀ m : ℕ, ∃ F, MeasurableSet F ∧ 0 < μ F ∧ μ F * 2 ^ m ≤ 1 := by
    intro m
    induction m with
    | zero => exact ⟨Set.univ, MeasurableSet.univ, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨F, hF, hF0, hFm⟩ := ih
      obtain ⟨B, hBF, hB, hB0, hBlt⟩ := hA F hF hF0
      have hsum : μ B + μ (F \ B) = μ F := by
        rw [measure_add_diff hB.nullMeasurableSet, Set.union_eq_right.2 hBF]
      have hd0 : 0 < μ (F \ B) := pos_iff_ne_zero.2 fun h0 => by
        rw [h0, add_zero] at hsum; exact hBlt.ne hsum
      have step : ∀ G, MeasurableSet G → 0 < μ G → μ G + μ G ≤ μ F →
          ∃ F, MeasurableSet F ∧ 0 < μ F ∧ μ F * 2 ^ (m+1) ≤ 1 := by
        intro G hG hG0 hGF
        refine ⟨G, hG, hG0, ?_⟩
        calc μ G * 2 ^ (m+1) = (μ G + μ G) * 2 ^ m := by rw [pow_succ]; ring
          _ ≤ μ F * 2 ^ m := by gcongr
          _ ≤ 1 := hFm
      rcases le_total (μ B) (μ (F \ B)) with hle | hle
      · exact step B hB hB0 (by rw [← hsum]; gcongr)
      · exact step (F \ B) (hF.diff hB) hd0 (by rw [← hsum, add_comm (μ B)]; gcongr)
  obtain ⟨F, hF, hF0, hFk⟩ := key k
  refine ⟨F, hF, hF0, le_trans ?_ hFk⟩
  gcongr
  have : (k : ℝ≥0∞) ≤ ((2 ^ k : ℕ) : ℝ≥0∞) := by exact_mod_cast (Nat.lt_two_pow_self).le
  simpa using this

lemma rokhlin_step (μ : Measure X) [IsProbabilityMeasure μ]
    (hA : Atomless μ) (T : X ≃ᵐ X) (hT : Ergodic T μ) (n : ℕ) :
    ∃ Q : X ≃ᵐ X, MeasurePreserving Q μ μ ∧
      (∀ x, minimalPeriod Q x = 1 ∨ minimalPeriod Q x = n + 1) ∧
      μ {x | Q x ≠ T x} ≤ 2 * ((n : ℝ≥0∞) + 1)⁻¹ := by
  obtain ⟨F, hF, hF0, hFk⟩ := exists_small hA ((n+1)*(n+1))
  have hh : 1 ≤ n + 1 := by omega
  have hB : MeasurableSet (rbase T F (n+1)) := measurableSet_rbase hF _
  have hD := rbase_disj (T := T) (F := F) (n+1)
  have hTm : MeasurePreserving T μ μ := hT.toMeasurePreserving
  refine ⟨towerEquiv hD hB hh, mp_tf hD μ hTm hB hh, minimalPeriod_tf hD hh, ?_⟩
  set B := rbase T F (n+1) with hBdef
  -- measure of the base
  have hlvl : ∀ l, μ (lvl T B l) = μ B := fun l =>
    ((hTm.symm T).iterate l).measure_preimage hB.nullMeasurableSet
  have hBle : μ B ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le]
    have hU : μ (⋃ l ∈ Finset.range (n+1), lvl T B l) = ∑ l ∈ Finset.range (n+1), μ (lvl T B l) := by
      refine measure_biUnion_finset ?_ (fun l _ => measurableSet_lvl T hB l)
      intro i hi j hj hij
      refine Set.disjoint_left.2 fun x hxi hxj => hij ?_
      exact hD x i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hxi hxj
    simp only [hlvl, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hU
    calc μ B * ((n : ℝ≥0∞) + 1) = ((n + 1 : ℕ) : ℝ≥0∞) * μ B := by push_cast; ring
      _ = _ := hU.symm
      _ ≤ 1 := prob_le_one
  -- the null set of points whose backward orbit misses `F`
  have hN : μ {z | ∀ i, (⇑T.symm)^[i] z ∉ F} = 0 := by
    set S := ⋃ i, (⇑T.symm)^[i] ⁻¹' F with hS
    have hSm : MeasurableSet S := MeasurableSet.iUnion fun i => (T.symm.measurable.iterate i) hF
    have hsub : S ⊆ T ⁻¹' S := by
      intro z hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
      refine Set.mem_iUnion.2 ⟨i+1, ?_⟩
      simp only [Set.mem_preimage] at hi ⊢
      rw [Function.iterate_succ_apply, T.symm_apply_apply]; exact hi
    rcases hT.ae_empty_or_univ_of_ae_le_preimage hSm.nullMeasurableSet hsub.eventuallyLE with h0 | h1
    · exfalso
      have : μ S = 0 := by rw [measure_congr h0, measure_empty]
      have hFS : F ⊆ S := fun z hz => Set.mem_iUnion.2 ⟨0, hz⟩
      exact hF0.ne' (measure_mono_null hFS this)
    · have : μ Sᶜ = 0 := ae_eq_univ.1 h1
      have e : {z | ∀ i, (⇑T.symm)^[i] z ∉ F} = Sᶜ := by ext; simp [hS]
      rw [e, this]
  have hoff : μ {x | ∀ l < n + 1, x ∉ lvl T B l} ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    have hsub : {x | ∀ l < n + 1, x ∉ lvl T B l} ⊆
        {z | ∀ i, (⇑T.symm)^[i] z ∉ F} ∪ ⋃ j ∈ Finset.range (n+1), (⇑T)^[j+1] ⁻¹' F := by
      intro z hz
      by_contra hc
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage,
        Finset.mem_range, not_or, not_forall, not_not, not_exists, not_and] at hc
      obtain ⟨⟨i, hi⟩, hj⟩ := hc
      obtain ⟨l, hl, hzl⟩ := rbase_cover (n+1) hh ⟨i, hi⟩ (fun j hj1 hjh => by
        have := hj (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this)
      exact hz l hl hzl
    calc μ {x | ∀ l < n + 1, x ∉ lvl T B l}
        ≤ μ ({z | ∀ i, (⇑T.symm)^[i] z ∉ F} ∪ ⋃ j ∈ Finset.range (n+1), (⇑T)^[j+1] ⁻¹' F) :=
          measure_mono hsub
      _ ≤ μ {z | ∀ i, (⇑T.symm)^[i] z ∉ F} + μ (⋃ j ∈ Finset.range (n+1), (⇑T)^[j+1] ⁻¹' F) :=
          measure_union_le _ _
      _ ≤ 0 + ∑ j ∈ Finset.range (n+1), μ ((⇑T)^[j+1] ⁻¹' F) := by
          rw [hN]; gcongr; exact measure_biUnion_finset_le _ _
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * μ F := by
          rw [zero_add]
          simp only [fun j => (hTm.iterate (j+1)).measure_preimage hF.nullMeasurableSet,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
          rw [ENNReal.le_inv_iff_mul_le]
          calc ((n + 1 : ℕ) : ℝ≥0∞) * μ F * ((n : ℝ≥0∞) + 1)
              = μ F * (((n + 1) * (n + 1) : ℕ) : ℝ≥0∞) := by push_cast; ring
            _ ≤ 1 := hFk
  calc μ {x | towerEquiv hD hB hh x ≠ T x}
      ≤ μ (lvl T B (n + 1 - 1) ∪ {x | ∀ l < n + 1, x ∉ lvl T B l}) :=
        measure_mono (tf_ne_subset hD hh)
    _ ≤ μ (lvl T B (n + 1 - 1)) + μ {x | ∀ l < n + 1, x ∉ lvl T B l} := measure_union_le _ _
    _ ≤ ((n : ℝ≥0∞) + 1)⁻¹ + ((n : ℝ≥0∞) + 1)⁻¹ := by rw [hlvl]; exact add_le_add hBle hoff
    _ = 2 * ((n : ℝ≥0∞) + 1)⁻¹ := (two_mul _).symm

theorem part1 (μ : Measure X) [IsProbabilityMeasure μ]
    (hA : Atomless μ) (T : X ≃ᵐ X) (hT : Ergodic T μ) :
    ∃ P : ℕ → X ≃ᵐ X, (∀ n, MeasurePreserving (P n) μ μ) ∧ PascalPeriods P ∧
      Tendsto (fun n => μ {x | P n x ≠ T x}) atTop (𝓝 0) ∧ StrongConvergence μ P T := by
  choose P hPmp hPper hPle using rokhlin_step μ hA T hT
  have hlim : Tendsto (fun n : ℕ => 2 * ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofNat_ne_top)
  have hunif : Tendsto (fun n => μ {x | P n x ≠ T x}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hPle
  refine ⟨P, hPmp, ?_, hunif, ?_⟩
  · intro n x
    rcases hPper n x with h | h
    · exact ⟨0, by omega, by simp [h]⟩
    · exact ⟨1, by omega, by simp [h]⟩
  · intro s _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif
      (fun _ => zero_le) (fun n => measure_mono ?_)
    intro x hx heq
    simp only [Set.mem_setOf_eq] at hx
    rw [heq] at hx
    exact hx Iff.rfl

end General

lemma choose_ne_two {m k : ℕ} (hm : 3 ≤ m) : m.choose k ≠ 2 := by
  intro h2
  rcases Nat.lt_or_ge m k with hk | hk
  · rw [Nat.choose_eq_zero_of_lt hk] at h2; omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp at h2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases Nat.eq_or_lt_of_le hk with hkm | hkm
  · rw [← hkm, Nat.choose_self] at h2; omega
  have h3 : m'.choose k' + m'.choose (k'+1) = 2 := by rw [← Nat.choose_succ_succ]; exact h2
  have p1 : 0 < m'.choose k' := Nat.choose_pos (by omega)
  have p2 : 0 < m'.choose (k'+1) := Nat.choose_pos (by omega)
  have e1 : m'.choose k' = 1 := by omega
  have e2 : m'.choose (k'+1) = 1 := by omega
  rw [Nat.choose_eq_one_iff] at e1 e2
  omega

end MO88908

open MO88908 in
theorem OMA.solution : type_of% @OMA.S_mo_88908.main := by
  refine ⟨fun μ _ hA T hT => part1 μ hA T hT, ?_⟩
  have hprob : IsProbabilityMeasure OMA.S_mo_88908.twoMeasure := by
    constructor
    simp [OMA.S_mo_88908.twoMeasure, ENNReal.inv_two_add_inv_two]
  refine ⟨hprob, ⟨⟨OMA.S_mo_88908.flip.measurable, ?_⟩, ⟨fun s _ hs => ?_⟩⟩, ?_⟩
  · have hm : Measurable (⇑OMA.S_mo_88908.flip) := OMA.S_mo_88908.flip.measurable
    rw [OMA.S_mo_88908.twoMeasure, Measure.map_smul, Measure.map_add _ _ hm, Measure.map_dirac' hm,
      Measure.map_dirac' hm, add_comm]
    rfl
  · have key : (false ∈ s ↔ true ∈ s) := by
      have : false ∈ ⇑OMA.S_mo_88908.flip ⁻¹' s ↔ true ∈ s := Iff.rfl
      rw [hs] at this; exact this
    rw [Filter.eventuallyConst_set]
    by_cases ht : true ∈ s
    · left; exact Eventually.of_forall fun x => by cases x; exacts [key.2 ht, ht]
    · right; exact Eventually.of_forall fun x => by cases x; exacts [fun h => ht (key.1 h), ht]
  · rintro ⟨P, -, hPer, hS⟩
    have hid : ∀ n, 2 ≤ n → ∀ x, P n x = x := by
      intro n hn x
      by_contra hne
      have hx : P n x = !x := by
        generalize hy : (P n) x = y at hne ⊢
        cases x <;> cases y <;> simp_all
      have hx' : P n (!x) = x := by
        by_contra h'
        have : P n (!x) = !x := by
          generalize hy : (P n) (!x) = y at h' ⊢
          cases x <;> cases y <;> simp_all
        exact Bool.not_ne_self x ((P n).injective (this.trans hx.symm))
      have h2 : Function.IsPeriodicPt (P n) 2 x := by
        show (P n) ((P n) x) = x
        rw [hx, hx']
      obtain ⟨k, -, hk⟩ := hPer n x
      rw [Function.minimalPeriod_eq_prime h2 hne] at hk
      exact choose_ne_two (by omega : 3 ≤ n + 1) hk.symm
    have hev : (fun n => OMA.S_mo_88908.twoMeasure {x | ¬(P n x ∈ ({true} : Set Bool) ↔
        OMA.S_mo_88908.flip x ∈ ({true} : Set Bool))}) =ᶠ[atTop] fun _ => 1 := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have : {x | ¬(P n x ∈ ({true} : Set Bool) ↔
          OMA.S_mo_88908.flip x ∈ ({true} : Set Bool))} = Set.univ := by
        ext x
        simp only [hid n hn x, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        cases x <;> decide
      rw [this, measure_univ]
    have := (hS {true} trivial).congr' hev
    exact one_ne_zero (tendsto_const_nhds_iff.1 this)
