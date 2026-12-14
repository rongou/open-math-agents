import OMAStatements.S_mo_291812
-- Credit: @dynamicwebpaige

namespace MO291812Proof

open Finset

lemma ite_eq_ite_of_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℕ) else 0) = if Q then 1 else 0 := by
  by_cases hP : P
  · simp [hP, h.mp hP]
  · simp [hP, mt h.mpr hP]

lemma snoc_nat_monotone {d : ℕ} {a : Fin d → ℕ} {M : ℕ}
    (ha : Monotone a) (hb : ∀ j, a j ≤ M) :
    Monotone (Fin.snoc (α := fun _ => ℕ) a M) := by
  intro i j hij
  revert hij
  refine Fin.lastCases ?_ (fun i0 => ?_) i
  · intro hij
    have hj : j = Fin.last d := Fin.ext (le_antisymm (Nat.le_of_lt_succ j.isLt) hij)
    subst hj
    exact le_refl _
  · refine Fin.lastCases ?_ (fun j0 => ?_) j
    · intro _
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact hb i0
    · intro hij
      simp only [Fin.snoc_castSucc]
      exact ha (Fin.castSucc_le_castSucc_iff.mp hij)

lemma snoc_nat_le {d : ℕ} {a : Fin d → ℕ} {M : ℕ} (hb : ∀ j, a j ≤ M) :
    ∀ j : Fin (d + 1), Fin.snoc (α := fun _ => ℕ) a M j ≤ M := by
  intro j
  refine Fin.lastCases ?_ (fun j0 => ?_) j
  · simp
  · simp [hb j0]

/-- Extended cumulative coordinates on `Fin (d + 2)`: `0, a 0, ..., a (d - 1), N + 1`. -/
def aExt (d N : ℕ) (a : Fin d → ℕ) (k : Fin (d + 2)) : ℕ :=
  if hk0 : k.val = 0 then 0
  else if hkd : k.val ≤ d then a ⟨k.val - 1, by omega⟩
  else N + 1

lemma aExt_zero (d N : ℕ) (a : Fin d → ℕ) : aExt d N a 0 = 0 := by
  simp [aExt]

lemma aExt_last (d N : ℕ) (a : Fin d → ℕ) : aExt d N a (Fin.last (d + 1)) = N + 1 := by
  simp [aExt]

lemma aExt_mid {d N : ℕ} (a : Fin d → ℕ) (j : Fin d) :
    aExt d N a ⟨j.val + 1, by omega⟩ = a j := by
  unfold aExt
  have h2 : j.val + 1 ≤ d := by omega
  simp [h2]

lemma aExt_monotone {d N : ℕ} {a : Fin d → ℕ} (ha : Monotone a) (hb : ∀ j, a j ≤ N + 1) :
    Monotone (aExt d N a) := by
  intro i j hij
  unfold aExt
  split_ifs with hi0 hid hj0 hjd hj0' hjd'
  · exact le_refl 0
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · exact ha (show (⟨i.val - 1, by omega⟩ : Fin d) ≤ ⟨j.val - 1, by omega⟩ by
      change i.val - 1 ≤ j.val - 1; omega)
  · exact hb _
  · omega
  · omega
  · exact le_refl _

/-- Integer barycentric coordinates corresponding to cumulative tuple `a`. -/
def baryNat (d N : ℕ) (a : Fin d → ℕ) (i : Fin (d + 1)) : ℕ :=
  aExt d N a i.succ - aExt d N a i.castSucc

lemma sum_baryNat {d N : ℕ} {a : Fin d → ℕ} (ha : Monotone a) (hb : ∀ j, a j ≤ N + 1) :
    ∑ i : Fin (d + 1), baryNat d N a i = N + 1 := by
  have hm := aExt_monotone ha hb
  have htel : ∀ k : ℕ, (hk : k ≤ d + 1) →
      ∑ i : Fin k, (aExt d N a ⟨i.val + 1, by omega⟩ - aExt d N a ⟨i.val, by omega⟩) =
        aExt d N a ⟨k, by omega⟩ := by
    intro k hk
    induction k with
    | zero => simp [aExt_zero]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hle : aExt d N a ⟨m, by omega⟩ ≤ aExt d N a ⟨m + 1, by omega⟩ :=
        hm (show (⟨m, by omega⟩ : Fin (d + 2)) ≤ ⟨m + 1, by omega⟩ by
          change m ≤ m + 1; omega)
      omega
  have h := htel (d + 1) (le_refl _)
  have hlast : aExt d N a ⟨d + 1, by omega⟩ = N + 1 := by
    have : (⟨d + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) := Fin.ext rfl
    rw [this, aExt_last]
  rw [hlast] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => rfl

lemma baryNat_zero_eq {d N : ℕ} (a : Fin (d + 1) → ℕ) :
    baryNat (d + 1) N a 0 = a 0 := by
  simp [baryNat, aExt]

lemma baryNat_last_eq {d N : ℕ} (a : Fin (d + 1) → ℕ) :
    baryNat (d + 1) N a (Fin.last (d + 1)) = (N + 1) - a (Fin.last d) := by
  unfold baryNat
  have h1 : aExt (d + 1) N a (Fin.last (d + 1)).succ = N + 1 := aExt_last (d + 1) N a
  have h2eq : (Fin.last (d + 1)).castSucc = (⟨(Fin.last d).val + 1, by omega⟩ : Fin (d + 3)) := by
    ext; simp
  rw [h1, h2eq, aExt_mid]

lemma baryNat_mid_eq {d N : ℕ} (a : Fin (d + 1) → ℕ) (b : Fin d) :
    baryNat (d + 1) N a ⟨b.val + 1, by omega⟩ = a b.succ - a b.castSucc := by
  unfold baryNat
  have h1eq : (⟨b.val + 1, by omega⟩ : Fin (d + 2)).succ =
      (⟨(b.succ).val + 1, by omega⟩ : Fin (d + 3)) := by ext; simp
  have h2eq : (⟨b.val + 1, by omega⟩ : Fin (d + 2)).castSucc =
      (⟨(b.castSucc).val + 1, by omega⟩ : Fin (d + 3)) := by ext; simp
  rw [h1eq, h2eq, aExt_mid, aExt_mid]

/-- Real barycentric coordinates in `stdSimplex ℝ (Fin (d + 1))`. -/
noncomputable def baryReal (d N : ℕ) (a : Fin d → ℕ) (i : Fin (d + 1)) : ℝ :=
  (baryNat d N a i : ℝ) / (N + 1 : ℝ)

lemma baryReal_mem_stdSimplex {d N : ℕ} {a : Fin d → ℕ}
    (ha : Monotone a) (hb : ∀ j, a j ≤ N + 1) :
    baryReal d N a ∈ stdSimplex ℝ (Fin (d + 1)) := by
  refine ⟨fun i => by unfold baryReal; positivity, ?_⟩
  unfold baryReal
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_baryNat ha hb]
  have hpos : (N + 1 : ℝ) ≠ 0 := by positivity
  simp [hpos]

lemma baryReal_eq_zero_iff {d N : ℕ} (a : Fin d → ℕ) (i : Fin (d + 1)) :
    baryReal d N a i = 0 ↔ baryNat d N a i = 0 := by
  unfold baryReal
  have hpos : (N + 1 : ℝ) ≠ 0 := by positivity
  simp [div_eq_zero_iff, hpos]

/-- Sperner coloring condition on cumulative grid points. -/
def IsSperner (d N : ℕ) (col : (Fin d → ℕ) → Fin (d + 1)) : Prop :=
  ∀ a : Fin d → ℕ, Monotone a → (∀ j, a j ≤ N + 1) →
    ∀ i : Fin (d + 1), baryNat d N a i = 0 → col a ≠ i

/-- Vertex `r` of the Kuhn simplex `(v, π)`. -/
def kVertex {d N : ℕ} (v : Fin d → Fin (N + 1)) (π : Equiv.Perm (Fin d))
    (r : Fin (d + 1)) (j : Fin d) : ℕ :=
  (v j).val + if (π.symm j).val < r.val then 1 else 0

lemma kVertex_le {d N : ℕ} (v : Fin d → Fin (N + 1)) (π : Equiv.Perm (Fin d))
    (r : Fin (d + 1)) (j : Fin d) : kVertex v π r j ≤ N + 1 := by
  unfold kVertex
  have hv := (v j).isLt
  split_ifs <;> omega

/-- A Kuhn simplex `(v, π)` is valid if every vertex is monotone. -/
def IsValidKSimplex {d N : ℕ} (σ : (Fin d → Fin (N + 1)) × Equiv.Perm (Fin d)) : Prop :=
  ∀ r : Fin (d + 1), Monotone (kVertex σ.1 σ.2 r)

instance {d N : ℕ} : DecidablePred (@IsValidKSimplex d N) := by
  intro σ; unfold IsValidKSimplex; infer_instance

def kSimplices (d N : ℕ) : Finset ((Fin d → Fin (N + 1)) × Equiv.Perm (Fin d)) :=
  Finset.univ.filter IsValidKSimplex

def rainbowSimplices (d N : ℕ) (col : (Fin d → ℕ) → Fin (d + 1)) :
    Finset ((Fin d → Fin (N + 1)) × Equiv.Perm (Fin d)) :=
  (kSimplices d N).filter fun σ =>
    Finset.univ.image (fun r => col (kVertex σ.1 σ.2 r)) = Finset.univ

def doors (d N : ℕ) (col : (Fin d → ℕ) → Fin (d + 1)) :
    Finset (((Fin d → Fin (N + 1)) × Equiv.Perm (Fin d)) × Fin (d + 1)) :=
  ((kSimplices d N) ×ˢ Finset.univ).filter fun p =>
    (Finset.univ.erase p.2).image (fun s => col (kVertex p.1.1 p.1.2 s)) =
      Finset.univ.erase (Fin.last d)

/-- Cardinality of a finite set with a fixed-point-free involution is even. -/
lemma even_card_of_involution {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  classical
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    by_cases hE : S = ∅
    · subst hE
      simp only [card_empty] at h
      subst h
      exact ⟨0, rfl⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      have hfa : f a ∈ S := hmem a ha
      have hne_a : f a ≠ a := hne a ha
      let S' := (S.erase a).erase (f a)
      have hsub : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have hmem' : ∀ x ∈ S', f x ∈ S' := by
        intro x hx
        have hxS : x ∈ S := hsub hx
        have hxf : x ≠ f a := (mem_erase.mp hx).1
        have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hx).2).1
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmem x hxS⟩⟩
        · intro hfx
          apply hxa
          calc x = f (f x) := (hinv x hxS).symm
            _ = f (f a) := by rw [hfx]
            _ = a := hinv a ha
        · intro hfx
          apply hxf
          calc x = f (f x) := (hinv x hxS).symm
            _ = f a := by rw [hfx]
      have hcard : S.card = S'.card + 2 := by
        have h1 : f a ∈ S.erase a := mem_erase.mpr ⟨hne_a, hfa⟩
        have h2 : S'.card + 1 = (S.erase a).card := card_erase_add_one h1
        have h3 : (S.erase a).card + 1 = S.card := card_erase_add_one ha
        omega
      have hEv' : Even S'.card := ih S'.card (by omega) S' hmem'
        (fun x hx => hinv x (hsub hx)) (fun x hx => hne x (hsub hx)) rfl
      rw [← h, hcard]
      exact hEv'.add even_two

/-- For any coloring `g : Fin (d + 1) → Fin (d + 1)`, the number of `r` such that
`image g (univ.erase r) = univ.erase (Fin.last d)` has the same parity as
`if image g univ = univ then 1 else 0`. -/
lemma door_count_mod_two {d : ℕ} (g : Fin (d + 1) → Fin (d + 1)) :
    (Finset.univ.filter fun r : Fin (d + 1) =>
      (Finset.univ.erase r).image g = Finset.univ.erase (Fin.last d)).card % 2 =
    (if Finset.univ.image g = Finset.univ then 1 else 0) % 2 := by
  classical
  let D := Finset.univ.filter fun r : Fin (d + 1) =>
    (Finset.univ.erase r).image g = Finset.univ.erase (Fin.last d)
  by_cases hsurj : Finset.univ.image g = Finset.univ
  · have hbij : Function.Bijective g := by
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨fun y => ?_, rfl⟩
      have : y ∈ Finset.univ.image g := by rw [hsurj]; exact mem_univ y
      simpa using this
    obtain ⟨r0, hr0⟩ := hbij.2 (Fin.last d)
    have hD : D = {r0} := by
      ext r
      simp only [D, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hr
        by_contra hne
        have hr0_mem : r0 ∈ Finset.univ.erase r := mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩
        have : Fin.last d ∈ (Finset.univ.erase r).image g := hr0 ▸ mem_image_of_mem g hr0_mem
        rw [hr] at this
        exact (mem_erase.mp this).1 rfl
      · rintro rfl
        ext y
        simp only [mem_image, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨s, hs, rfl⟩
          intro hEq
          exact hs (hbij.1 (hEq.trans hr0.symm))
        · intro hy
          obtain ⟨s, hs⟩ := hbij.2 y
          refine ⟨s, ?_, hs⟩
          intro hEq
          exact hy (by rw [← hs, hEq, hr0])
    simp [D, hD, hsurj]
  · simp only [hsurj, ↓reduceIte, Nat.zero_mod]
    by_cases hne : D.Nonempty
    · obtain ⟨r1, hr1⟩ := hne
      have hr1_eq : (Finset.univ.erase r1).image g = Finset.univ.erase (Fin.last d) :=
        (mem_filter.mp hr1).2
      have hg1_ne_last : g r1 ≠ Fin.last d := by
        intro hEq
        apply hsurj
        ext y
        simp only [mem_univ, iff_true]
        by_cases hy : y = Fin.last d
        · subst hy; exact mem_image.mpr ⟨r1, mem_univ _, hEq⟩
        · have : y ∈ (Finset.univ.erase r1).image g := by
            rw [hr1_eq]; exact mem_erase.mpr ⟨hy, mem_univ _⟩
          exact image_subset_image (erase_subset _ _) this
      have hg1_mem : g r1 ∈ (Finset.univ.erase r1).image g := by
        rw [hr1_eq]; exact mem_erase.mpr ⟨hg1_ne_last, mem_univ _⟩
      obtain ⟨r2, hr2_mem, hr2_eq⟩ := mem_image.mp hg1_mem
      have hr2_ne : r2 ≠ r1 := (mem_erase.mp hr2_mem).1
      have hinj : Set.InjOn g (Finset.univ.erase r1 : Set (Fin (d + 1))) := by
        have hcard : ((Finset.univ.erase r1).image g).card = (Finset.univ.erase r1).card := by
          rw [hr1_eq]; simp
        exact Finset.injOn_of_card_image_eq hcard
      have hD : D = {r1, r2} := by
        ext r
        simp only [D, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hr
          by_contra hnot
          push Not at hnot
          have hr_in : r ∈ Finset.univ.erase r1 := mem_erase.mpr ⟨hnot.1, mem_univ _⟩
          have hgr_ne : g r ≠ g r1 := by
            intro hEq
            have : r = r2 := hinj hr_in hr2_mem (hEq.trans hr2_eq.symm)
            exact hnot.2 this
          have hgr_mem : g r ∈ (Finset.univ.erase r).image g := by
            have h1 : g r ∈ Finset.univ.erase (Fin.last d) := by
              rw [← hr1_eq]; exact mem_image_of_mem g hr_in
            rw [← hr] at h1
            exact h1
          obtain ⟨s, hs_mem, hs_eq⟩ := mem_image.mp hgr_mem
          have hs_ne_r : s ≠ r := (mem_erase.mp hs_mem).1
          by_cases hs1 : s = r1
          · exact hgr_ne (by rw [← hs_eq, hs1])
          · have hs_in : s ∈ Finset.univ.erase r1 := mem_erase.mpr ⟨hs1, mem_univ _⟩
            exact hs_ne_r (hinj hs_in hr_in hs_eq)
        · rintro (hr | hr)
          · rw [hr]; exact hr1_eq
          · rw [hr, ← hr1_eq]
            ext y
            simp only [mem_image, mem_erase, mem_univ, and_true]
            constructor
            · rintro ⟨s, hs, rfl⟩
              by_cases hs1 : s = r1
              · exact ⟨r2, hr2_ne, by rw [hr2_eq, hs1]⟩
              · exact ⟨s, hs1, rfl⟩
            · rintro ⟨s, hs, rfl⟩
              by_cases hs2 : s = r2
              · exact ⟨r1, Ne.symm hr2_ne, by rw [hs2, hr2_eq]⟩
              · exact ⟨s, hs2, rfl⟩
      rw [show (Finset.univ.filter fun r : Fin (d + 1) =>
        (Finset.univ.erase r).image g = Finset.univ.erase (Fin.last d)) = D from rfl, hD]
      rw [card_pair (Ne.symm hr2_ne)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [D, hne]

lemma doors_card_mod_two (d N : ℕ) (col : (Fin d → ℕ) → Fin (d + 1)) :
    (doors d N col).card % 2 = (rainbowSimplices d N col).card % 2 := by
  classical
  have h1 : (doors d N col).card =
      ∑ σ ∈ kSimplices d N,
        (Finset.univ.filter fun r : Fin (d + 1) =>
          (Finset.univ.erase r).image (fun s => col (kVertex σ.1 σ.2 s)) =
            Finset.univ.erase (Fin.last d)).card := by
    unfold doors
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.card_filter]
  have h2 : (rainbowSimplices d N col).card =
      ∑ σ ∈ kSimplices d N,
        if Finset.univ.image (fun r => col (kVertex σ.1 σ.2 r)) = Finset.univ then 1 else 0 := by
    unfold rainbowSimplices
    rw [Finset.card_filter]
  rw [h1, h2]
  rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => door_count_mod_two _

/-- Cyclic shift up on `Fin (d + 1)`: `0 ↦ 1, ..., d - 1 ↦ d, d ↦ 0`. -/
def shiftUp (d : ℕ) : Equiv.Perm (Fin (d + 1)) where
  toFun k := if h : k.val + 1 < d + 1 then ⟨k.val + 1, h⟩ else 0
  invFun k := if h : 0 < k.val then ⟨k.val - 1, by omega⟩ else Fin.last d
  left_inv k := by
    ext
    dsimp only
    have hk := k.isLt
    split_ifs with h1 h2 h3
    · dsimp only; omega
    · dsimp only at h2; omega
    · simp only [Fin.val_zero, lt_self_iff_false] at h3
    · simp only [Fin.val_last]; omega
  right_inv k := by
    ext
    dsimp only
    have hk := k.isLt
    split_ifs with h1 h2 h3
    · dsimp only; omega
    · dsimp only at h2; omega
    · simp only [Fin.val_last] at h3; omega
    · simp only [Fin.val_zero]; omega

lemma shiftUp_symm_zero (d : ℕ) : (shiftUp d).symm 0 = Fin.last d := by
  ext; simp [shiftUp]

lemma shiftUp_last (d : ℕ) : shiftUp d (Fin.last d) = 0 := by
  ext; simp [shiftUp]

lemma shiftUp_val_of_lt {d : ℕ} {k : Fin (d + 1)} (h : k.val + 1 < d + 1) :
    (shiftUp d k).val = k.val + 1 := by
  change (if h' : k.val + 1 < d + 1 then (⟨k.val + 1, h'⟩ : Fin (d + 1)) else 0).val = k.val + 1
  rw [dif_pos h]

lemma shiftUp_symm_val_of_pos {d : ℕ} {k : Fin (d + 1)} (h : 0 < k.val) :
    ((shiftUp d).symm k).val = k.val - 1 := by
  change (if h' : 0 < k.val then (⟨k.val - 1, by omega⟩ : Fin (d + 1)) else Fin.last d).val = k.val - 1
  rw [dif_pos h]

/-- Boundary door predicate on `Fin (d + 1)`. -/
def IsBoundaryDoor {d N : ℕ}
    (p : ((Fin (d + 1) → Fin (N + 1)) × Equiv.Perm (Fin (d + 1))) × Fin (d + 2)) : Prop :=
  p.2 = 0 ∧ p.1.2 0 = Fin.last d ∧ (p.1.1 (Fin.last d)).val = N

instance {d N : ℕ} : DecidablePred (@IsBoundaryDoor d N) := by
  intro p; unfold IsBoundaryDoor; infer_instance

/-- Interior pivot map on facets of Kuhn `(d + 1)`-simplices. -/
def kPivot {d N : ℕ}
    (p : ((Fin (d + 1) → Fin (N + 1)) × Equiv.Perm (Fin (d + 1))) × Fin (d + 2)) :
    ((Fin (d + 1) → Fin (N + 1)) × Equiv.Perm (Fin (d + 1))) × Fin (d + 2) :=
  let v := p.1.1
  let π := p.1.2
  let r := p.2
  if hr0 : r.val = 0 then
    if hv : (v (π 0)).val < N then
      let v' : Fin (d + 1) → Fin (N + 1) :=
        fun j => if hj : j = π 0 then ⟨(v j).val + 1, by subst hj; omega⟩ else v j
      ((v', (shiftUp d).trans π), Fin.last (d + 1))
    else p
  else if hrd : r.val = d + 1 then
    if hv : 0 < (v (π (Fin.last d))).val then
      let v' : Fin (d + 1) → Fin (N + 1) :=
        fun j => if j = π (Fin.last d) then ⟨(v j).val - 1, by omega⟩ else v j
      ((v', (shiftUp d).symm.trans π), 0)
    else p
  else
    let r0 : Fin (d + 1) := ⟨r.val - 1, by omega⟩
    let r1 : Fin (d + 1) := ⟨r.val, by omega⟩
    ((v, (Equiv.swap r0 r1).trans π), r)

lemma kVertex_swap_eq {d N : ℕ} (v : Fin (d + 1) → Fin (N + 1)) (π : Equiv.Perm (Fin (d + 1)))
    (r : Fin (d + 2)) (_hr0 : r.val ≠ 0) (hrd : r.val ≠ d + 1)
    (s : Fin (d + 2)) (hs : s ≠ r) :
    kVertex v ((Equiv.swap (⟨r.val - 1, by omega⟩ : Fin (d + 1)) ⟨r.val, by omega⟩).trans π) s =
      kVertex v π s := by
  ext j
  unfold kVertex
  congr 1
  apply ite_eq_ite_of_iff
  simp only [Equiv.symm_trans_apply, Equiv.symm_swap]
  set r0 : Fin (d + 1) := ⟨r.val - 1, by omega⟩
  set r1 : Fin (d + 1) := ⟨r.val, by omega⟩
  have hs_ne : s.val ≠ r.val := fun h => hs (Fin.ext h)
  by_cases ht0 : π.symm j = r0
  · rw [ht0, Equiv.swap_apply_left]
    change r.val < s.val ↔ r.val - 1 < s.val
    omega
  · by_cases ht1 : π.symm j = r1
    · rw [ht1, Equiv.swap_apply_right]
      change r.val - 1 < s.val ↔ r.val < s.val
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne ht0 ht1]

lemma kVertex_shiftUp_eq {d N : ℕ} (v : Fin (d + 1) → Fin (N + 1)) (π : Equiv.Perm (Fin (d + 1)))
    (hv : (v (π 0)).val < N) (s : Fin (d + 1)) :
    let v' : Fin (d + 1) → Fin (N + 1) :=
      fun j => if hj : j = π 0 then ⟨(v j).val + 1, by subst hj; omega⟩ else v j
    kVertex v' ((shiftUp d).trans π) s.castSucc = kVertex v π s.succ := by
  intro v'
  ext j
  unfold kVertex
  by_cases hj : j = π 0
  · subst hj
    have hv' : (v' (π 0)).val = (v (π 0)).val + 1 := by simp [v']
    rw [hv']
    have h1 : ¬ (((shiftUp d).trans π).symm (π 0)).val < s.castSucc.val := by
      simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply, shiftUp_symm_zero,
        Fin.val_last, Fin.val_castSucc]
      omega
    have h2 : (π.symm (π 0)).val < s.succ.val := by
      simp
    rw [if_neg h1, if_pos h2, add_zero]
  · have hv' : (v' j).val = (v j).val := by simp [v', hj]
    rw [hv']
    congr 1
    apply ite_eq_ite_of_iff
    simp only [Equiv.symm_trans_apply, Fin.val_castSucc, Fin.val_succ]
    have hpos : 0 < (π.symm j).val := by
      by_contra h0
      have hEq : π.symm j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact hj (by rw [← hEq, Equiv.apply_symm_apply])
    rw [shiftUp_symm_val_of_pos hpos]
    omega

lemma kVertex_shiftUp_last {d N : ℕ} (v : Fin (d + 1) → Fin (N + 1)) (π : Equiv.Perm (Fin (d + 1)))
    (hv : (v (π 0)).val < N) (j : Fin (d + 1)) :
    let v' : Fin (d + 1) → Fin (N + 1) :=
      fun j => if hj : j = π 0 then ⟨(v j).val + 1, by subst hj; omega⟩ else v j
    kVertex v' ((shiftUp d).trans π) (Fin.last (d + 1)) j = kVertex v π 1 j + 1 := by
  intro v'
  unfold kVertex
  have h1 : (((shiftUp d).trans π).symm j).val < (Fin.last (d + 1)).val := by
    simp only [Fin.val_last]; exact (((shiftUp d).trans π).symm j).isLt
  rw [if_pos h1]
  by_cases hj : j = π 0
  · subst hj
    simp [v']
  · have hv' : (v' j).val = (v j).val := by simp [v', hj]
    have hnot : ¬ (π.symm j).val < (1 : Fin (d + 2)).val := by
      intro hlt
      have h0 : π.symm j = 0 := Fin.ext (by
        have h1v : (1 : Fin (d + 2)).val = 1 := rfl
        simp only [Fin.val_zero]; omega)
      exact hj (by rw [← h0, Equiv.apply_symm_apply])
    rw [hv', if_neg hnot, add_zero]

lemma kVertex_shiftDown_eq {d N : ℕ} (v : Fin (d + 1) → Fin (N + 1)) (π : Equiv.Perm (Fin (d + 1)))
    (hv : 0 < (v (π (Fin.last d))).val) (s : Fin (d + 1)) :
    let v' : Fin (d + 1) → Fin (N + 1) :=
      fun j => if j = π (Fin.last d) then ⟨(v j).val - 1, by omega⟩ else v j
    kVertex v' ((shiftUp d).symm.trans π) s.succ = kVertex v π s.castSucc := by
  intro v'
  ext j
  unfold kVertex
  by_cases hj : j = π (Fin.last d)
  · subst hj
    have hv' : (v' (π (Fin.last d))).val = (v (π (Fin.last d))).val - 1 := by simp [v']
    rw [hv']
    have h1 : (((shiftUp d).symm.trans π).symm (π (Fin.last d))).val < s.succ.val := by
      simp [shiftUp_last]
    have h2 : ¬ (π.symm (π (Fin.last d))).val < s.castSucc.val := by
      simp only [Equiv.symm_apply_apply, Fin.val_last, Fin.val_castSucc]; omega
    rw [if_pos h1, if_neg h2, add_zero]
    omega
  · have hv' : (v' j).val = (v j).val := by simp [v', hj]
    rw [hv']
    congr 1
    apply ite_eq_ite_of_iff
    simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Fin.val_succ, Fin.val_castSucc]
    have hlt : (π.symm j).val + 1 < d + 1 := by
      have hne : π.symm j ≠ Fin.last d := fun hEq =>
        hj (by rw [← hEq, Equiv.apply_symm_apply])
      have := (π.symm j).isLt
      have hne' : (π.symm j).val ≠ d := fun h => hne (Fin.ext h)
      omega
    rw [shiftUp_val_of_lt hlt]
    omega

lemma kVertex_shiftDown_zero {d N : ℕ} (v : Fin (d + 1) → Fin (N + 1)) (π : Equiv.Perm (Fin (d + 1)))
    (hv : 0 < (v (π (Fin.last d))).val) (j : Fin (d + 1)) :
    let v' : Fin (d + 1) → Fin (N + 1) :=
      fun j => if j = π (Fin.last d) then ⟨(v j).val - 1, by omega⟩ else v j
    kVertex v' ((shiftUp d).symm.trans π) 0 j + 1 = kVertex v π (Fin.last d).castSucc j := by
  intro v'
  unfold kVertex
  simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, add_zero, Fin.val_castSucc, Fin.val_last]
  by_cases hj : j = π (Fin.last d)
  · subst hj
    have hv' : (v' (π (Fin.last d))).val = (v (π (Fin.last d))).val - 1 := by simp [v']
    rw [hv']
    simp only [Equiv.symm_apply_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
    omega
  · have hv' : (v' j).val = (v j).val := by simp [v', hj]
    rw [hv']
    have hlt : (π.symm j).val < d := by
      have hne : π.symm j ≠ Fin.last d := fun hEq =>
        hj (by rw [← hEq, Equiv.apply_symm_apply])
      have := (π.symm j).isLt
      have hne' : (π.symm j).val ≠ d := fun h => hne (Fin.ext h)
      omega
    rw [if_pos hlt]

lemma interior_door_case0 {d N : ℕ} {col : (Fin (d + 1) → ℕ) → Fin (d + 2)}
    {v : Fin (d + 1) → Fin (N + 1)} {π : Equiv.Perm (Fin (d + 1))} {r : Fin (d + 2)}
    (hdoor : ((v, π), r) ∈ doors (d + 1) N col)
    (hnb : ¬ IsBoundaryDoor ((v, π), r))
    (hr0 : r.val = 0) :
    (v (π 0)).val < N := by
  have hval : IsValidKSimplex (v, π) := (mem_filter.mp (mem_product.mp (mem_filter.mp hdoor).1).1).2
  have hle := (v (π 0)).isLt
  by_contra hnot
  have heqN : (v (π 0)).val = N := by omega
  have hlast : π 0 = Fin.last d := by
    by_contra hne
    have h1 := hval 1 (show π 0 ≤ Fin.last d from Fin.le_last _)
    dsimp only at h1
    unfold kVertex at h1
    have hlt0 : (π.symm (π 0)).val < (1 : Fin (d + 2)).val := by simp
    have hnot1 : ¬ (π.symm (Fin.last d)).val < (1 : Fin (d + 2)).val := by
      intro hlt
      have h0 : π.symm (Fin.last d) = 0 := Fin.ext (by
        have h1v : (1 : Fin (d + 2)).val = 1 := rfl
        simp only [Fin.val_zero]; omega)
      exact hne (by rw [← h0, Equiv.apply_symm_apply])
    rw [if_pos hlt0, if_neg hnot1, add_zero] at h1
    have := (v (Fin.last d)).isLt
    omega
  apply hnb
  refine ⟨Fin.ext hr0, hlast, ?_⟩
  rwa [← hlast]

lemma interior_door_caselast {d N : ℕ} {col : (Fin (d + 1) → ℕ) → Fin (d + 2)}
    (hcol : IsSperner (d + 1) N col)
    {v : Fin (d + 1) → Fin (N + 1)} {π : Equiv.Perm (Fin (d + 1))} {r : Fin (d + 2)}
    (hdoor : ((v, π), r) ∈ doors (d + 1) N col)
    (hrd : r.val = d + 1) :
    0 < (v (π (Fin.last d))).val := by
  have hval : IsValidKSimplex (v, π) := (mem_filter.mp (mem_product.mp (mem_filter.mp hdoor).1).1).2
  have himg : (Finset.univ.erase r).image (fun s => col (kVertex v π s)) =
      Finset.univ.erase (Fin.last (d + 1)) := (mem_filter.mp hdoor).2
  by_contra hnot
  have heq0 : (v (π (Fin.last d))).val = 0 := by omega
  have hzero : π (Fin.last d) = 0 := by
    by_contra hne
    have h1 := hval (Fin.last d).castSucc (Fin.zero_le (π (Fin.last d)))
    dsimp only at h1
    unfold kVertex at h1
    have hlt0 : (π.symm 0).val < ((Fin.last d).castSucc : Fin (d + 2)).val := by
      have hne' : π.symm 0 ≠ Fin.last d := fun hEq =>
        hne (by rw [← hEq, Equiv.apply_symm_apply])
      have := (π.symm 0).isLt
      have hne'' : (π.symm 0).val ≠ d := fun h => hne' (Fin.ext h)
      simp only [Fin.val_castSucc, Fin.val_last]; omega
    have hnot1 : ¬ (π.symm (π (Fin.last d))).val < ((Fin.last d).castSucc : Fin (d + 2)).val := by
      simp
    rw [if_pos hlt0, if_neg hnot1, add_zero] at h1
    omega
  have h0mem : (0 : Fin (d + 2)) ∈ (Finset.univ.erase r).image (fun s => col (kVertex v π s)) := by
    rw [himg]
    exact mem_erase.mpr ⟨by simp [Fin.ext_iff], mem_univ _⟩
  obtain ⟨s, hs_mem, hs_col⟩ := mem_image.mp h0mem
  have hs_ne : s ≠ r := (mem_erase.mp hs_mem).1
  have hs_lt : s.val < d + 1 := by
    have := s.isLt
    have : s.val ≠ d + 1 := fun h => hs_ne (Fin.ext (by omega))
    omega
  have hkv0 : kVertex v π s 0 = 0 := by
    unfold kVertex
    have h1 : (π.symm 0).val = d := by
      rw [← hzero, Equiv.symm_apply_apply]; rfl
    have h2 : ¬ (π.symm 0).val < s.val := by omega
    rw [if_neg h2, add_zero, ← hzero]
    exact heq0
  exact hcol (kVertex v π s) (hval s) (kVertex_le v π s) 0 (by rw [baryNat_zero_eq, hkv0]) hs_col

lemma interior_door_casemid {d N : ℕ} {col : (Fin (d + 1) → ℕ) → Fin (d + 2)}
    (hcol : IsSperner (d + 1) N col)
    {v : Fin (d + 1) → Fin (N + 1)} {π : Equiv.Perm (Fin (d + 1))} {r : Fin (d + 2)}
    (hdoor : ((v, π), r) ∈ doors (d + 1) N col)
    (hr0 : r.val ≠ 0) (hrd : r.val ≠ d + 1) :
    IsValidKSimplex (v,
      (Equiv.swap (⟨r.val - 1, by omega⟩ : Fin (d + 1)) ⟨r.val, by omega⟩).trans π) := by
  have hval : IsValidKSimplex (v, π) := (mem_filter.mp (mem_product.mp (mem_filter.mp hdoor).1).1).2
  have himg : (Finset.univ.erase r).image (fun s => col (kVertex v π s)) =
      Finset.univ.erase (Fin.last (d + 1)) := (mem_filter.mp hdoor).2
  set r0 : Fin (d + 1) := ⟨r.val - 1, by omega⟩
  set r1 : Fin (d + 1) := ⟨r.val, by omega⟩
  set π' := (Equiv.swap r0 r1).trans π
  have hr0_ne_r1 : r0 ≠ r1 := fun h => by
    have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
  have hπ0_ne_π1 : π r0 ≠ π r1 := fun h => hr0_ne_r1 (π.injective h)
  intro s
  by_cases hs : s = r
  · subst hs
    by_contra hnot
    unfold Monotone at hnot
    push Not at hnot
    obtain ⟨j, k, hjk, hgt⟩ := hnot
    dsimp only at hgt
    have hlt : j < k := lt_of_le_of_ne hjk (by rintro rfl; omega)
    set rm1 : Fin (d + 2) := ⟨s.val - 1, by omega⟩
    set rp1 : Fin (d + 2) := ⟨s.val + 1, by omega⟩
    have hm1 : kVertex v π rm1 j ≤ kVertex v π rm1 k := hval rm1 hjk
    have hp1 : kVertex v π rp1 j ≤ kVertex v π rp1 k := hval rp1 hjk
    have hsymm_eq : ∀ x : Fin (d + 1),
        kVertex v π' s x = kVertex v π rm1 x + if x = π r1 then 1 else 0 := by
      intro x
      unfold kVertex
      by_cases hx1 : x = π r1
      · subst hx1
        have h1 : (π'.symm (π r1)).val < s.val := by
          simp only [π', Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.symm_apply_apply,
            Equiv.swap_apply_right]
          dsimp [r0]; omega
        have h2 : ¬ (π.symm (π r1)).val < rm1.val := by
          simp only [Equiv.symm_apply_apply]; dsimp [r1, rm1]; omega
        rw [if_pos h1, if_neg h2, if_pos rfl, add_zero]
      · by_cases hx0 : x = π r0
        · subst hx0
          have h1 : ¬ (π'.symm (π r0)).val < s.val := by
            simp only [π', Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.symm_apply_apply,
              Equiv.swap_apply_left]
            dsimp [r1]; omega
          have h2 : ¬ (π.symm (π r0)).val < rm1.val := by
            simp only [Equiv.symm_apply_apply]; dsimp [r0, rm1]; omega
          rw [if_neg h1, if_neg h2, if_neg hx1, add_zero, add_zero]
        · have hne0 : π.symm x ≠ r0 := fun h => hx0 (by rw [← h, Equiv.apply_symm_apply])
          have hne1 : π.symm x ≠ r1 := fun h => hx1 (by rw [← h, Equiv.apply_symm_apply])
          rw [if_neg hx1, add_zero]
          congr 1
          apply ite_eq_ite_of_iff
          simp only [π', Equiv.symm_trans_apply, Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          have hne0' : (π.symm x).val ≠ s.val - 1 := fun h => hne0 (Fin.ext h)
          dsimp [rm1]; omega
    have hp1_eq : ∀ x : Fin (d + 1),
        kVertex v π rp1 x = kVertex v π' s x + if x = π r0 then 1 else 0 := by
      intro x
      rw [hsymm_eq]
      unfold kVertex
      by_cases hx0 : x = π r0
      · subst hx0
        have h1 : (π.symm (π r0)).val < rp1.val := by
          simp only [Equiv.symm_apply_apply]; dsimp [r0, rp1]; omega
        have h2 : ¬ (π.symm (π r0)).val < rm1.val := by
          simp only [Equiv.symm_apply_apply]; dsimp [r0, rm1]; omega
        rw [if_pos h1, if_neg h2, if_neg hπ0_ne_π1, if_pos rfl, add_zero]
      · by_cases hx1 : x = π r1
        · subst hx1
          have h1 : (π.symm (π r1)).val < rp1.val := by
            simp only [Equiv.symm_apply_apply]; dsimp [r1, rp1]; omega
          have h2 : ¬ (π.symm (π r1)).val < rm1.val := by
            simp only [Equiv.symm_apply_apply]; dsimp [r1, rm1]; omega
          rw [if_pos h1, if_neg h2, if_pos rfl, if_neg hx0, add_zero, add_zero]
        · have hne0 : (π.symm x).val ≠ s.val - 1 := fun h =>
            hx0 (by rw [← show π.symm x = r0 from Fin.ext h, Equiv.apply_symm_apply])
          have hne1 : (π.symm x).val ≠ s.val := fun h =>
            hx1 (by rw [← show π.symm x = r1 from Fin.ext h, Equiv.apply_symm_apply])
          rw [if_neg hx1, if_neg hx0, add_zero, add_zero]
          congr 1
          apply ite_eq_ite_of_iff
          dsimp [rp1, rm1]; omega
    rw [hsymm_eq j, hsymm_eq k] at hgt
    have hj_eq : j = π r1 := by
      by_contra hne
      rw [if_neg hne, add_zero] at hgt
      split_ifs at hgt <;> omega
    have hk_ne_r1 : k ≠ π r1 := fun hEq => lt_irrefl _ (hj_eq ▸ hEq ▸ hlt)
    have heq_rm1 : kVertex v π rm1 j = kVertex v π rm1 k := by
      rw [if_pos hj_eq, if_neg hk_ne_r1, add_zero] at hgt
      omega
    have hk_eq : k = π r0 := by
      by_contra hne
      have hj_ne_r0 : j ≠ π r0 := fun h => hπ0_ne_π1 (h.symm.trans hj_eq)
      rw [hp1_eq j, hp1_eq k, hsymm_eq j, hsymm_eq k,
        if_pos hj_eq, if_neg hj_ne_r0, if_neg hk_ne_r1, if_neg hne] at hp1
      omega
    have hsucc : k.val = j.val + 1 := by
      by_contra hne
      have hjlt : j.val < k.val := hlt
      have hmid_lt : j.val + 1 < k.val := by omega
      set m : Fin (d + 1) := ⟨j.val + 1, by omega⟩
      have hm_gt : j < m := by change j.val < j.val + 1; omega
      have hm_lt : m < k := by change j.val + 1 < k.val; omega
      have hm_ne_j : m ≠ π r1 := by rw [← hj_eq]; exact ne_of_gt hm_gt
      have hm_ne_k : m ≠ π r0 := by rw [← hk_eq]; exact ne_of_lt hm_lt
      have hj_ne_r0 : j ≠ π r0 := fun h => hπ0_ne_π1 (h.symm.trans hj_eq)
      have h1 : kVertex v π rm1 j ≤ kVertex v π rm1 m := hval rm1 (le_of_lt hm_gt)
      have h2 : kVertex v π rm1 m ≤ kVertex v π rm1 k := hval rm1 (le_of_lt hm_lt)
      have h3 : kVertex v π rp1 j ≤ kVertex v π rp1 m := hval rp1 (le_of_lt hm_gt)
      rw [hp1_eq j, hp1_eq m, hsymm_eq j, hsymm_eq m,
        if_pos hj_eq, if_neg hj_ne_r0, if_neg hm_ne_j, if_neg hm_ne_k] at h3
      omega
    have hv_eq : (v j).val = (v k).val := by
      unfold kVertex at heq_rm1
      have h1 : ¬ (π.symm j).val < rm1.val := by
        rw [hj_eq, Equiv.symm_apply_apply]; dsimp [r1, rm1]; omega
      have h2 : ¬ (π.symm k).val < rm1.val := by
        rw [hk_eq, Equiv.symm_apply_apply]; dsimp [r0, rm1]; omega
      rw [if_neg h1, if_neg h2, add_zero, add_zero] at heq_rm1
      exact heq_rm1
    have hjb_lt : j.val < d := by have := k.isLt; omega
    set b : Fin d := ⟨j.val, hjb_lt⟩
    have hcol_mem : (⟨b.val + 1, by omega⟩ : Fin (d + 2)) ∈
        (Finset.univ.erase s).image (fun t => col (kVertex v π t)) := by
      rw [himg]
      exact mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, mem_univ _⟩
    obtain ⟨t, ht_mem, ht_col⟩ := mem_image.mp hcol_mem
    have ht_ne : t ≠ s := (mem_erase.mp ht_mem).1
    have ht_eq : kVertex v π t b.castSucc = kVertex v π t b.succ := by
      have hbc : b.castSucc = j := Fin.ext rfl
      have hbs : b.succ = k := Fin.ext hsucc.symm
      rw [hbc, hbs]
      unfold kVertex
      rw [hv_eq]
      congr 1
      apply ite_eq_ite_of_iff
      rw [hj_eq, hk_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have hts : t.val ≠ s.val := fun h => ht_ne (Fin.ext h)
      dsimp [r0, r1]; omega
    exact hcol (kVertex v π t) (hval t) (kVertex_le v π t) ⟨b.val + 1, by omega⟩
      (by rw [baryNat_mid_eq, ht_eq, Nat.sub_self]) ht_col
  · rw [kVertex_swap_eq v π r hr0 hrd s hs]
    exact hval s

lemma kPivot_mem {d N : ℕ} {col : (Fin (d + 1) → ℕ) → Fin (d + 2)}
    (hcol : IsSperner (d + 1) N col)
    (p : ((Fin (d + 1) → Fin (N + 1)) × Equiv.Perm (Fin (d + 1))) × Fin (d + 2))
    (hp : p ∈ (doors (d + 1) N col).filter (fun q => ¬ IsBoundaryDoor q)) :
    kPivot p ∈ (doors (d + 1) N col).filter (fun q => ¬ IsBoundaryDoor q) := by
  rcases p with ⟨⟨v, π⟩, r⟩
  have hdoor : ((v, π), r) ∈ doors (d + 1) N col := (mem_filter.mp hp).1
  have hnb : ¬ IsBoundaryDoor ((v, π), r) := (mem_filter.mp hp).2
  have hval : IsValidKSimplex (v, π) := (mem_filter.mp (mem_product.mp (mem_filter.mp hdoor).1).1).2
  have himg : (Finset.univ.erase r).image (fun s => col (kVertex v π s)) =
      Finset.univ.erase (Fin.last (d + 1)) := (mem_filter.mp hdoor).2
  unfold kPivot
  dsimp only
  split_ifs with hr0 hv hrd hv2
  · set v' : Fin (d + 1) → Fin (N + 1) :=
      fun j => if hj : j = π 0 then ⟨(v j).val + 1, by subst hj; omega⟩ else v j
    set π' := (shiftUp d).trans π
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
      mem_univ _⟩, ?_⟩, ?_⟩
    · intro s
      by_cases hsl : s = Fin.last (d + 1)
      · subst hsl
        intro a b hab
        rw [kVertex_shiftUp_last v π hv a, kVertex_shiftUp_last v π hv b]
        exact Nat.add_le_add_right (hval 1 hab) 1
      · have hlt : s.val < d + 1 := by
          have := s.isLt
          have : s.val ≠ d + 1 := fun h => hsl (Fin.ext h)
          omega
        let s0 : Fin (d + 1) := ⟨s.val, hlt⟩
        have hs0 : s0.castSucc = s := Fin.ext rfl
        rw [← hs0, kVertex_shiftUp_eq v π hv s0]
        exact hval s0.succ
    · dsimp only
      conv_rhs => rw [← himg]
      ext c
      simp only [mem_image, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hlt : s.val < d + 1 := by
          have := s.isLt
          have : s.val ≠ d + 1 := fun h => hs (Fin.ext h)
          omega
        let s0 : Fin (d + 1) := ⟨s.val, hlt⟩
        have hs0 : s0.castSucc = s := Fin.ext rfl
        refine ⟨s0.succ, ?_, ?_⟩
        · intro hEq; have := congrArg Fin.val hEq; simp at this; omega
        · rw [← hs0, kVertex_shiftUp_eq v π hv s0]
      · rintro ⟨s, hs, rfl⟩
        have hpos : 0 < s.val := by
          have : s.val ≠ 0 := fun h => hs (Fin.ext (by omega))
          omega
        let s0 : Fin (d + 1) := ⟨s.val - 1, by omega⟩
        have hs0 : s0.succ = s := Fin.ext (by simp [s0]; omega)
        refine ⟨s0.castSucc, ?_, ?_⟩
        · intro hEq; have := congrArg Fin.val hEq; simp [s0] at this; omega
        · rw [kVertex_shiftUp_eq v π hv s0, hs0]
    · intro hbd; exact absurd hbd.1 (by simp [Fin.ext_iff])
  · exact absurd (interior_door_case0 hdoor hnb hr0) hv
  · set v' : Fin (d + 1) → Fin (N + 1) :=
      fun j => if j = π (Fin.last d) then ⟨(v j).val - 1, by omega⟩ else v j
    set π' := (shiftUp d).symm.trans π
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
      mem_univ _⟩, ?_⟩, ?_⟩
    · intro s
      by_cases hs0 : s = 0
      · subst hs0
        intro a b hab
        have h := hval (Fin.last d).castSucc hab
        have ha := kVertex_shiftDown_zero v π hv2 a
        have hb := kVertex_shiftDown_zero v π hv2 b
        dsimp only [v', π'] at h ha hb ⊢
        omega
      · have hpos : 0 < s.val := by
          have : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
          omega
        let s0 : Fin (d + 1) := ⟨s.val - 1, by omega⟩
        have hs0' : s0.succ = s := Fin.ext (by simp [s0]; omega)
        rw [← hs0', kVertex_shiftDown_eq v π hv2 s0]
        exact hval s0.castSucc
    · dsimp only
      conv_rhs => rw [← himg]
      ext c
      simp only [mem_image, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hpos : 0 < s.val := by
          have : s.val ≠ 0 := fun h => hs (Fin.ext h)
          omega
        let s0 : Fin (d + 1) := ⟨s.val - 1, by omega⟩
        have hs0' : s0.succ = s := Fin.ext (by simp [s0]; omega)
        refine ⟨s0.castSucc, ?_, ?_⟩
        · intro hEq; have := congrArg Fin.val hEq; simp [s0] at this; omega
        · rw [← hs0', kVertex_shiftDown_eq v π hv2 s0]
      · rintro ⟨s, hs, rfl⟩
        have hlt : s.val < d + 1 := by
          have := s.isLt
          have : s.val ≠ d + 1 := fun h => hs (Fin.ext (by omega))
          omega
        let s0 : Fin (d + 1) := ⟨s.val, hlt⟩
        have hs0' : s0.castSucc = s := Fin.ext rfl
        refine ⟨s0.succ, ?_, ?_⟩
        · intro hEq; have := congrArg Fin.val hEq; simp at this
        · rw [kVertex_shiftDown_eq v π hv2 s0, hs0']
    · intro hbd
      rcases hbd with ⟨_, hπ0, hvN⟩
      dsimp only at hπ0 hvN
      have hπ0' : π' 0 = π (Fin.last d) := by simp [π', shiftUp_symm_zero]
      have hfl : Fin.last d = π (Fin.last d) := by rw [← hπ0', hπ0]
      have hlt : (v' (Fin.last d)).val < N := by
        rw [hfl]
        simp only [v', ↓reduceIte]
        have := (v (π (Fin.last d))).isLt
        omega
      omega
  · exact absurd (interior_door_caselast hcol hdoor hrd) hv2
  · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      interior_door_casemid hcol hdoor hr0 hrd⟩, mem_univ _⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [← himg]
      refine Finset.image_congr fun s hs => ?_
      rw [kVertex_swap_eq v π r hr0 hrd s (mem_erase.mp hs).1]
    · intro hbd; exact hr0 (congrArg Fin.val hbd.1)

lemma kPivot_invol {d N : ℕ} {col : (Fin (d + 1) → ℕ) → Fin (d + 2)}
    (hcol : IsSperner (d + 1) N col)
    (p : ((Fin (d + 1) → Fin (N + 1)) × Equiv.Perm (Fin (d + 1))) × Fin (d + 2))
    (hp : p ∈ (doors (d + 1) N col).filter (fun q => ¬ IsBoundaryDoor q)) :
    kPivot (kPivot p) = p := by
  rcases p with ⟨⟨v, π⟩, r⟩
  have hdoor : ((v, π), r) ∈ doors (d + 1) N col := (mem_filter.mp hp).1
  have hnb : ¬ IsBoundaryDoor ((v, π), r) := (mem_filter.mp hp).2
  by_cases hr0 : r.val = 0
  · have hv := interior_door_case0 hdoor hnb hr0
    let v' : Fin (d + 1) → Fin (N + 1) :=
      fun j => if hj : j = π 0 then ⟨(v j).val + 1, by subst hj; omega⟩ else v j
    let π' := (shiftUp d).trans π
    have hstep1 : kPivot ((v, π), r) = ((v', π'), Fin.last (d + 1)) := by
      unfold kPivot; simp only [hr0, ↓reduceDIte, hv]; rfl
    rw [hstep1]
    have heqd : (Fin.last (d + 1)).val = d + 1 := by simp
    have hπlast : π' (Fin.last d) = π 0 := by simp [π', shiftUp_last]
    have hpos : 0 < (v' (π' (Fin.last d))).val := by rw [hπlast]; simp [v']
    have hstep2 : kPivot ((v', π'), Fin.last (d + 1)) =
        ((fun j => if j = π' (Fin.last d) then ⟨(v' j).val - 1, by omega⟩ else v' j,
          (shiftUp d).symm.trans π'), 0) := by
      unfold kPivot; simp only [heqd, Nat.succ_ne_zero, ↓reduceDIte, hpos]
    rw [hstep2]
    ext1
    · ext1
      · funext j
        ext
        dsimp only
        rw [hπlast]
        by_cases hj : j = π 0
        · subst hj; simp [v']
        · simp [v', hj]
      · ext x; simp [π']
    · exact Fin.ext hr0.symm
  · by_cases hrd : r.val = d + 1
    · have hv2 := interior_door_caselast hcol hdoor hrd
      let v' : Fin (d + 1) → Fin (N + 1) :=
        fun j => if j = π (Fin.last d) then ⟨(v j).val - 1, by omega⟩ else v j
      let π' := (shiftUp d).symm.trans π
      have hstep1 : kPivot ((v, π), r) = ((v', π'), 0) := by
        unfold kPivot; simp only [hrd, Nat.succ_ne_zero, ↓reduceDIte, hv2]; rfl
      rw [hstep1]
      have hπ0 : π' 0 = π (Fin.last d) := by simp [π', shiftUp_symm_zero]
      have hltN : (v' (π' 0)).val < N := by
        rw [hπ0]; simp only [v', ↓reduceIte]; have := (v (π (Fin.last d))).isLt; omega
      have hstep2 : kPivot ((v', π'), 0) =
          ((fun j => if hj : j = π' 0 then ⟨(v' j).val + 1, by subst hj; omega⟩ else v' j,
            (shiftUp d).trans π'), Fin.last (d + 1)) := by
        unfold kPivot; simp only [Fin.val_zero, ↓reduceDIte, hltN]
      rw [hstep2]
      ext1
      · ext1
        · funext j
          ext
          dsimp only
          by_cases hj : j = π' 0
          · have hj' : j = π (Fin.last d) := hj.trans hπ0
            rw [dif_pos hj]
            dsimp only [v']
            rw [if_pos hj']
            dsimp only
            rw [hj']
            omega
          · have hj' : j ≠ π (Fin.last d) := fun h => hj (h.trans hπ0.symm)
            rw [dif_neg hj]
            dsimp only [v']
            rw [if_neg hj']
        · ext x; simp [π']
      · exact Fin.ext (by simp [hrd])
    · let r0 : Fin (d + 1) := ⟨r.val - 1, by omega⟩
      let r1 : Fin (d + 1) := ⟨r.val, by omega⟩
      have hstep1 : kPivot ((v, π), r) = ((v, (Equiv.swap r0 r1).trans π), r) := by
        unfold kPivot; simp only [hr0, ↓reduceDIte, hrd]; rfl
      rw [hstep1]
      have hstep2 : kPivot ((v, (Equiv.swap r0 r1).trans π), r) =
          ((v, (Equiv.swap r0 r1).trans ((Equiv.swap r0 r1).trans π)), r) := by
        unfold kPivot; simp only [hr0, ↓reduceDIte, hrd]; rfl
      rw [hstep2]
      ext1
      · ext1
        · rfl
        · ext x; simp
      · rfl

lemma kPivot_ne {d N : ℕ} {col : (Fin (d + 1) → ℕ) → Fin (d + 2)}
    (hcol : IsSperner (d + 1) N col)
    (p : ((Fin (d + 1) → Fin (N + 1)) × Equiv.Perm (Fin (d + 1))) × Fin (d + 2))
    (hp : p ∈ (doors (d + 1) N col).filter (fun q => ¬ IsBoundaryDoor q)) :
    kPivot p ≠ p := by
  rcases p with ⟨⟨v, π⟩, r⟩
  have hdoor : ((v, π), r) ∈ doors (d + 1) N col := (mem_filter.mp hp).1
  have hnb : ¬ IsBoundaryDoor ((v, π), r) := (mem_filter.mp hp).2
  unfold kPivot
  dsimp only
  split_ifs with hr0 hv hrd hv2
  · intro hEq
    have := congrArg (fun x => x.2.val) hEq
    simp only [Fin.val_last] at this
    omega
  · exact absurd (interior_door_case0 hdoor hnb hr0) hv
  · intro hEq
    have := congrArg (fun x => x.2.val) hEq
    simp only [Fin.val_zero] at this
    omega
  · exact absurd (interior_door_caselast hcol hdoor hrd) hv2
  · intro hEq
    have hπ : ((Equiv.swap (⟨r.val - 1, by omega⟩ : Fin (d + 1)) ⟨r.val, by omega⟩).trans π) = π :=
      congrArg (fun x => x.1.2) hEq
    have h0 := congrArg (fun e => e ⟨r.val - 1, by omega⟩) hπ
    simp only [Equiv.trans_apply, Equiv.swap_apply_left] at h0
    have := π.injective h0
    simp only [Fin.ext_iff] at this
    omega

/-- Restriction of a Sperner coloring to the top facet `a (Fin.last d) = N + 1`. -/
def restrictCol {d N : ℕ} (col : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (a : Fin d → ℕ) : Fin (d + 1) :=
  let a' : Fin (d + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) a (N + 1)
  if h : (col a').val < d + 1 then ⟨(col a').val, h⟩ else 0

lemma restrictCol_val {d N : ℕ} {col : (Fin (d + 1) → ℕ) → Fin (d + 2)}
    (hcol : IsSperner (d + 1) N col) {a : Fin d → ℕ}
    (ha : Monotone a) (hb : ∀ j, a j ≤ N + 1) :
    (restrictCol (N := N) col a).castSucc = col (Fin.snoc (α := fun _ => ℕ) a (N + 1)) := by
  have ha' := snoc_nat_monotone ha hb
  have hb' := snoc_nat_le hb
  have hne : col (Fin.snoc (α := fun _ => ℕ) a (N + 1)) ≠ Fin.last (d + 1) := by
    apply hcol _ ha' hb' (Fin.last (d + 1))
    rw [baryNat_last_eq, Fin.snoc_last, Nat.sub_self]
  have hlt : (col (Fin.snoc (α := fun _ => ℕ) a (N + 1))).val < d + 1 := by
    have := (col (Fin.snoc (α := fun _ => ℕ) a (N + 1))).isLt
    have hne' : (col (Fin.snoc (α := fun _ => ℕ) a (N + 1))).val ≠ d + 1 := fun h => hne (Fin.ext h)
    omega
  ext
  simp [restrictCol, hlt]

lemma aExt_snoc {d N : ℕ} (a : Fin d → ℕ) (k : Fin (d + 2)) :
    aExt (d + 1) N (Fin.snoc (α := fun _ => ℕ) a (N + 1)) k.castSucc = aExt d N a k := by
  unfold aExt
  have hk := k.isLt
  simp only [Fin.val_castSucc]
  by_cases h0 : k.val = 0
  · simp [h0]
  · rw [dif_neg h0, dif_neg h0]
    have hle1 : k.val ≤ d + 1 := by omega
    rw [dif_pos hle1]
    by_cases hd : k.val ≤ d
    · rw [dif_pos hd]
      have hidx : (⟨k.val - 1, by omega⟩ : Fin (d + 1)) = (⟨k.val - 1, by omega⟩ : Fin d).castSucc :=
        Fin.ext rfl
      rw [hidx, Fin.snoc_castSucc]
    · rw [dif_neg hd]
      have hidx : (⟨k.val - 1, by omega⟩ : Fin (d + 1)) = Fin.last d := by
        ext; simp only [Fin.val_last]; omega
      rw [hidx, Fin.snoc_last]

lemma restrictCol_isSperner {d N : ℕ} {col : (Fin (d + 1) → ℕ) → Fin (d + 2)}
    (hcol : IsSperner (d + 1) N col) :
    IsSperner d N (restrictCol (N := N) col) := by
  intro a ha hb i hi hEq
  have ha' := snoc_nat_monotone ha hb
  have hb' := snoc_nat_le hb
  have hba : baryNat (d + 1) N (Fin.snoc (α := fun _ => ℕ) a (N + 1)) i.castSucc =
      baryNat d N a i := by
    unfold baryNat
    rw [Fin.succ_castSucc, aExt_snoc, aExt_snoc]
  have hne := hcol _ ha' hb' i.castSucc (by rw [hba, hi])
  apply hne
  rw [← restrictCol_val hcol ha hb, hEq]

/-- Extend a permutation `π₀ : Perm (Fin d)` to `Perm (Fin (d + 1))` fixing `0 ↦ Fin.last d`. -/
def extendPerm {d : ℕ} (π₀ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun k := if h : 0 < k.val then (π₀ ⟨k.val - 1, by omega⟩).castSucc else Fin.last d
  invFun j := if h : j.val < d then (π₀.symm ⟨j.val, h⟩).succ else 0
  left_inv k := by
    ext
    dsimp only
    split_ifs with h1 h2 h3
    · simp only [Fin.val_succ, Fin.val_castSucc]
      have heq : (⟨(π₀ ⟨k.val - 1, by omega⟩).val, h2⟩ : Fin d) = π₀ ⟨k.val - 1, by omega⟩ :=
        Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply]; dsimp only; omega
    · exact absurd (π₀ ⟨k.val - 1, by omega⟩).isLt h2
    · simp only [Fin.val_last, lt_self_iff_false] at h3
    · simp only [Fin.val_zero]; omega
  right_inv j := by
    ext
    dsimp only
    have hj := j.isLt
    split_ifs with h1 h2 h3
    · simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
      have heq : (⟨(π₀.symm ⟨j.val, h1⟩).val, by omega⟩ : Fin d) = π₀.symm ⟨j.val, h1⟩ :=
        Fin.ext rfl
      rw [heq, Equiv.apply_symm_apply]
    · simp only [Fin.val_succ] at h2; omega
    · simp only [Fin.val_zero, lt_self_iff_false] at h3
    · simp only [Fin.val_last]; omega

lemma extendPerm_zero {d : ℕ} (π₀ : Equiv.Perm (Fin d)) :
    extendPerm π₀ 0 = Fin.last d := by
  ext; simp [extendPerm]

lemma kVertex_extend {d N : ℕ} (v₀ : Fin d → Fin (N + 1)) (π₀ : Equiv.Perm (Fin d))
    (s : Fin (d + 1)) :
    kVertex (Fin.snoc (α := fun _ => Fin (N + 1)) v₀ (Fin.last N)) (extendPerm π₀) s.succ =
      Fin.snoc (α := fun _ => ℕ) (kVertex v₀ π₀ s) (N + 1) := by
  ext j
  refine Fin.lastCases ?_ (fun j0 => ?_) j
  · unfold kVertex
    simp only [Fin.snoc_last, Fin.val_last, Fin.val_succ]
    have hsymm : (extendPerm π₀).symm (Fin.last d) = 0 := by
      ext; simp [extendPerm]
    simp [hsymm]
  · unfold kVertex
    simp only [Fin.snoc_castSucc, Fin.val_succ]
    congr 1
    apply ite_eq_ite_of_iff
    have hsymm : ((extendPerm π₀).symm j0.castSucc).val = (π₀.symm j0).val + 1 := by
      simp [extendPerm, j0.isLt]
    rw [hsymm]
    omega

lemma boundary_doors_card_eq {d N : ℕ} (col : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (hcol : IsSperner (d + 1) N col) :
    ((doors (d + 1) N col).filter IsBoundaryDoor).card =
      (rainbowSimplices d N (restrictCol (N := N) col)).card := by
  classical
  symm
  refine Finset.card_bij
    (fun σ₀ _ => ((Fin.snoc (α := fun _ => Fin (N + 1)) σ₀.1 (Fin.last N), extendPerm σ₀.2), 0))
    ?_ ?_ ?_
  · intro ⟨v₀, π₀⟩ hσ₀
    have hval₀ : IsValidKSimplex (v₀, π₀) := (mem_filter.mp (mem_filter.mp hσ₀).1).2
    have hrain₀ : Finset.univ.image (fun r => restrictCol (N := N) col (kVertex v₀ π₀ r)) =
        Finset.univ := (mem_filter.mp hσ₀).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
      mem_univ _⟩, ?_⟩, ?_⟩
    · intro s
      refine Fin.cases ?_ (fun s0 => ?_) s
      · have hEq : kVertex (Fin.snoc (α := fun _ => Fin (N + 1)) v₀ (Fin.last N))
            (extendPerm π₀) 0 =
            Fin.snoc (α := fun _ => ℕ) (fun j => (v₀ j).val) N := by
          ext j
          unfold kVertex
          simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, add_zero]
          refine Fin.lastCases (by simp) (fun j0 => by simp) j
        rw [hEq]
        refine snoc_nat_monotone ?_ (fun j => Nat.le_of_lt_succ (v₀ j).isLt)
        have h0 := hval₀ 0
        intro i j hij
        have := h0 hij
        simpa [kVertex] using this
      · rw [kVertex_extend]
        exact snoc_nat_monotone (hval₀ s0) (kVertex_le v₀ π₀ s0)
    · dsimp only
      ext c
      simp only [mem_image, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨s0, rfl⟩ := Fin.exists_succ_eq.mpr hs
        rw [kVertex_extend, ← restrictCol_val hcol (hval₀ s0) (kVertex_le v₀ π₀ s0)]
        exact Fin.castSucc_ne_last _
      · intro hc
        have hlt : c.val < d + 1 := by
          have := c.isLt
          have hne : c.val ≠ d + 1 := fun h => hc (Fin.ext h)
          omega
        let c0 : Fin (d + 1) := ⟨c.val, hlt⟩
        have hc0_mem : c0 ∈
            Finset.univ.image (fun r => restrictCol (N := N) col (kVertex v₀ π₀ r)) := by
          rw [hrain₀]; exact mem_univ _
        obtain ⟨s0, _, hs0⟩ := mem_image.mp hc0_mem
        refine ⟨s0.succ, Fin.succ_ne_zero s0, ?_⟩
        rw [kVertex_extend, ← restrictCol_val hcol (hval₀ s0) (kVertex_le v₀ π₀ s0), hs0]
        ext; rfl
    · exact ⟨rfl, extendPerm_zero π₀, by simp⟩
  · intro ⟨v₁, π₁⟩ _ ⟨v₂, π₂⟩ _ hEq
    have hv : Fin.snoc (α := fun _ => Fin (N + 1)) v₁ (Fin.last N) =
        Fin.snoc (α := fun _ => Fin (N + 1)) v₂ (Fin.last N) :=
      congrArg (fun p => p.1.1) hEq
    have hπ : extendPerm π₁ = extendPerm π₂ := congrArg (fun p => p.1.2) hEq
    ext1
    · funext j
      have := congrFun hv j.castSucc
      simpa using this
    · ext k
      have := congrArg (fun e => (e k.succ).val) hπ
      simpa [extendPerm] using this
  · intro ⟨⟨v, π⟩, r⟩ hp
    have hdoor : ((v, π), r) ∈ doors (d + 1) N col := (mem_filter.mp hp).1
    have hbd : IsBoundaryDoor ((v, π), r) := (mem_filter.mp hp).2
    have hval : IsValidKSimplex (v, π) := (mem_filter.mp (mem_product.mp (mem_filter.mp hdoor).1).1).2
    have himg : (Finset.univ.erase r).image (fun s => col (kVertex v π s)) =
        Finset.univ.erase (Fin.last (d + 1)) := (mem_filter.mp hdoor).2
    rcases hbd with ⟨hr0, hπ0, hvN⟩
    dsimp only at hr0 hπ0 hvN
    subst hr0
    let v₀ : Fin d → Fin (N + 1) := fun j => v j.castSucc
    have hπ_lt : ∀ k : Fin d, (π k.succ).val < d := by
      intro k
      have hne : π k.succ ≠ Fin.last d := by
        rw [← hπ0]
        exact fun h => Fin.succ_ne_zero k (π.injective h)
      have := (π k.succ).isLt
      have hne' : (π k.succ).val ≠ d := fun h => hne (Fin.ext h)
      omega
    have hπs_pos : ∀ j : Fin d, 0 < (π.symm j.castSucc).val := by
      intro j
      have hne : π.symm j.castSucc ≠ 0 := fun h => by
        have := congrArg π h
        rw [Equiv.apply_symm_apply, hπ0] at this
        exact Fin.castSucc_ne_last j this
      have hne' : (π.symm j.castSucc).val ≠ 0 := fun h => hne (Fin.ext h)
      omega
    let π₀ : Equiv.Perm (Fin d) :=
      { toFun := fun k => ⟨(π k.succ).val, hπ_lt k⟩
        invFun := fun j => ⟨(π.symm j.castSucc).val - 1, by
          have := (π.symm j.castSucc).isLt; have := hπs_pos j; omega⟩
        left_inv := fun k => by
          ext
          have h1 : (⟨(π k.succ).val, hπ_lt k⟩ : Fin d).castSucc = π k.succ := Fin.ext rfl
          dsimp only
          rw [h1, Equiv.symm_apply_apply]
          simp
        right_inv := fun j => by
          ext
          have h1 : (⟨(π.symm j.castSucc).val - 1, by
            have := (π.symm j.castSucc).isLt; have := hπs_pos j; omega⟩ : Fin d).succ =
              π.symm j.castSucc := by
            ext; simp only [Fin.val_succ]; have := hπs_pos j; omega
          dsimp only
          rw [h1, Equiv.apply_symm_apply]
          rfl }
    have hv_eq : Fin.snoc (α := fun _ => Fin (N + 1)) v₀ (Fin.last N) = v := by
      funext j
      refine Fin.lastCases ?_ (fun j0 => ?_) j
      · ext; simp [hvN]
      · simp [v₀]
    have hπ_eq : extendPerm π₀ = π := by
      ext k
      refine Fin.cases ?_ (fun k0 => ?_) k
      · simp [extendPerm, hπ0]
      · simp only [extendPerm, Equiv.coe_fn_mk, Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.val_castSucc, π₀]
    have hval₀ : IsValidKSimplex (v₀, π₀) := by
      intro s i j hij
      have h := hval s.succ (Fin.castSucc_le_castSucc_iff.mpr hij)
      rw [← hv_eq, ← hπ_eq, kVertex_extend] at h
      simpa using h
    refine ⟨(v₀, π₀), ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hval₀⟩, ?_⟩
      ext c0
      simp only [mem_image, mem_univ, true_and, iff_true]
      have hc_mem : c0.castSucc ∈
          (Finset.univ.erase (0 : Fin (d + 2))).image (fun s => col (kVertex v π s)) := by
        rw [himg]
        exact mem_erase.mpr ⟨Fin.castSucc_ne_last c0, mem_univ _⟩
      obtain ⟨s, hs, hsc⟩ := mem_image.mp hc_mem
      obtain ⟨s0, rfl⟩ := Fin.exists_succ_eq.mpr (mem_erase.mp hs).1
      refine ⟨s0, ?_⟩
      rw [← hv_eq, ← hπ_eq, kVertex_extend] at hsc
      have hrc := restrictCol_val hcol (hval₀ s0) (kVertex_le v₀ π₀ s0)
      rw [hsc] at hrc
      exact Fin.castSucc_injective _ hrc
    · simp [hv_eq, hπ_eq]

/-- Sperner's Lemma (odd count of rainbow Kuhn simplices). -/
lemma sperner_odd (d N : ℕ) (col : (Fin d → ℕ) → Fin (d + 1)) (hcol : IsSperner d N col) :
    Odd (rainbowSimplices d N col).card := by
  induction d with
  | zero =>
    have hcard : (rainbowSimplices 0 N col).card = 1 := by
      let σ0 : (Fin 0 → Fin (N + 1)) × Equiv.Perm (Fin 0) := (Fin.elim0, Equiv.refl _)
      have hEq : rainbowSimplices 0 N col = {σ0} := by
        ext σ
        simp only [rainbowSimplices, kSimplices, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro _
          ext1
          · funext j; exact Fin.elim0 j
          · ext j; exact Fin.elim0 j
        · rintro rfl
          refine ⟨fun r i j _ => Fin.elim0 i, ?_⟩
          ext c
          simp only [mem_image, mem_univ, true_and, iff_true]
          exact ⟨0, Fin.ext (by omega)⟩
      rw [hEq, card_singleton]
    rw [hcard]
    exact odd_one
  | succ d ih =>
    have hpar := doors_card_mod_two (d + 1) N col
    have hsplit : (doors (d + 1) N col).card =
        ((doors (d + 1) N col).filter IsBoundaryDoor).card +
        ((doors (d + 1) N col).filter fun p => ¬ IsBoundaryDoor p).card := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : IsBoundaryDoor p <;> simp [h]
    have hev : Even ((doors (d + 1) N col).filter fun p => ¬ IsBoundaryDoor p).card :=
      even_card_of_involution _ kPivot (kPivot_mem hcol) (kPivot_invol hcol) (kPivot_ne hcol)
    have hbd : ((doors (d + 1) N col).filter IsBoundaryDoor).card =
        (rainbowSimplices d N (restrictCol (N := N) col)).card :=
      boundary_doors_card_eq col hcol
    have hodd_prev : Odd (rainbowSimplices d N (restrictCol (N := N) col)).card :=
      ih (restrictCol (N := N) col) (restrictCol_isSperner hcol)
    rw [Nat.odd_iff] at hodd_prev ⊢
    rcases hev with ⟨k, hk⟩
    omega

/-- Existence of a rainbow Kuhn simplex. -/
lemma sperner_exists (d N : ℕ) (col : (Fin d → ℕ) → Fin (d + 1)) (hcol : IsSperner d N col) :
    ∃ σ ∈ kSimplices d N,
      Finset.univ.image (fun r => col (kVertex σ.1 σ.2 r)) = Finset.univ := by
  have hodd := sperner_odd d N col hcol
  have hpos : 0 < (rainbowSimplices d N col).card := by
    rcases hodd with ⟨k, hk⟩; omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  exact ⟨σ, (mem_filter.mp hσ).1, (mem_filter.mp hσ).2⟩

/-- Diameter bound on barycentric coordinates of vertices of a single Kuhn simplex. -/
lemma kVertex_baryReal_dist_le {d N : ℕ} {v : Fin d → Fin (N + 1)} {π : Equiv.Perm (Fin d)}
    (hval : IsValidKSimplex (v, π)) (r s : Fin (d + 1)) :
    dist (baryReal d N (kVertex v π r)) (baryReal d N (kVertex v π s)) ≤ 2 / (N + 1 : ℝ) := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  unfold baryReal baryNat
  have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hdiff_ext : ∀ k : Fin (d + 2),
      |(aExt d N (kVertex v π r) k : ℝ) - (aExt d N (kVertex v π s) k : ℝ)| ≤ 1 := by
    intro k
    unfold aExt
    split_ifs with h1 h2
    · simp
    · unfold kVertex
      push_cast
      split_ifs <;> norm_num
    · simp
  have hmono_r : aExt d N (kVertex v π r) i.castSucc ≤ aExt d N (kVertex v π r) i.succ :=
    aExt_monotone (hval r) (kVertex_le v π r) (Fin.castSucc_le_succ i)
  have hmono_s : aExt d N (kVertex v π s) i.castSucc ≤ aExt d N (kVertex v π s) i.succ :=
    aExt_monotone (hval s) (kVertex_le v π s) (Fin.castSucc_le_succ i)
  rw [← sub_div, abs_div, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos]
  rw [Nat.cast_sub hmono_r, Nat.cast_sub hmono_s]
  have h1 := hdiff_ext i.succ
  have h2 := hdiff_ext i.castSucc
  have hEq :
      ((aExt d N (kVertex v π r) i.succ : ℝ) - (aExt d N (kVertex v π r) i.castSucc : ℝ)) -
      ((aExt d N (kVertex v π s) i.succ : ℝ) - (aExt d N (kVertex v π s) i.castSucc : ℝ)) =
      ((aExt d N (kVertex v π r) i.succ : ℝ) - (aExt d N (kVertex v π s) i.succ : ℝ)) -
      ((aExt d N (kVertex v π r) i.castSucc : ℝ) - (aExt d N (kVertex v π s) i.castSucc : ℝ)) := by
    ring
  rw [hEq]
  calc
    |((aExt d N (kVertex v π r) i.succ : ℝ) - (aExt d N (kVertex v π s) i.succ : ℝ)) -
      ((aExt d N (kVertex v π r) i.castSucc : ℝ) - (aExt d N (kVertex v π s) i.castSucc : ℝ))|
      ≤ |(aExt d N (kVertex v π r) i.succ : ℝ) - (aExt d N (kVertex v π s) i.succ : ℝ)| +
        |(aExt d N (kVertex v π r) i.castSucc : ℝ) - (aExt d N (kVertex v π s) i.castSucc : ℝ)| :=
        abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-- The KKM Lemma on `stdSimplex ℝ (Fin (d + 1))`. -/
theorem kkm_lemma {d : ℕ} (A : Fin (d + 1) → Set (Fin (d + 1) → ℝ))
    (hclosed : ∀ i, IsClosed (A i))
    (hcover : ∀ x ∈ stdSimplex ℝ (Fin (d + 1)), ∃ i : Fin (d + 1), x i ≠ 0 ∧ x ∈ A i) :
    ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ i : Fin (d + 1), x ∈ A i := by
  classical
  have hseq : ∀ N : ℕ, ∃ p : Fin (d + 1) → (Fin (d + 1) → ℝ),
      (∀ i, p i ∈ stdSimplex ℝ (Fin (d + 1))) ∧
      (∀ i, p i ∈ A i) ∧
      (∀ i j, dist (p i) (p j) ≤ 2 / (N + 1 : ℝ)) := by
    intro N
    let col : (Fin d → ℕ) → Fin (d + 1) := fun a =>
      if h : Monotone a ∧ ∀ j, a j ≤ N + 1 then
        (hcover (baryReal d N a) (baryReal_mem_stdSimplex h.1 h.2)).choose
      else 0
    have hcol : IsSperner d N col := by
      intro a ha hb i hi hEq
      have hspec := (hcover (baryReal d N a) (baryReal_mem_stdSimplex ha hb)).choose_spec
      have hcol_eq : col a = (hcover (baryReal d N a) (baryReal_mem_stdSimplex ha hb)).choose := by
        simp [col, ha, hb]
      rw [hcol_eq] at hEq
      rw [hEq] at hspec
      exact hspec.1 ((baryReal_eq_zero_iff a i).mpr hi)
    obtain ⟨⟨v, π⟩, hσ_mem, hrain⟩ := sperner_exists d N col hcol
    have hval : IsValidKSimplex (v, π) := (mem_filter.mp hσ_mem).2
    have hex : ∀ i : Fin (d + 1), ∃ r : Fin (d + 1), col (kVertex v π r) = i := by
      intro i
      have hi : i ∈ Finset.univ.image (fun r => col (kVertex v π r)) := by
        rw [hrain]; exact mem_univ i
      obtain ⟨r, _, hr⟩ := mem_image.mp hi
      exact ⟨r, hr⟩
    let rOf : Fin (d + 1) → Fin (d + 1) := fun i => (hex i).choose
    refine ⟨fun i => baryReal d N (kVertex v π (rOf i)), ?_, ?_, ?_⟩
    · intro i
      exact baryReal_mem_stdSimplex (hval (rOf i)) (kVertex_le v π (rOf i))
    · intro i
      set r := rOf i
      have hri : col (kVertex v π r) = i := (hex i).choose_spec
      have ha := hval r
      have hb := kVertex_le v π r
      have hspec := (hcover (baryReal d N (kVertex v π r))
        (baryReal_mem_stdSimplex ha hb)).choose_spec
      have hcol_eq : col (kVertex v π r) =
          (hcover (baryReal d N (kVertex v π r))
            (baryReal_mem_stdSimplex ha hb)).choose := by
        simp [col, ha, hb]
      rw [hcol_eq] at hri
      change baryReal d N (kVertex v π r) ∈ A i
      rw [← hri]
      exact hspec.2
    · intro i j
      exact kVertex_baryReal_dist_le hval (rOf i) (rOf j)
  choose p hp_mem hp_A hp_dist using hseq
  have hcomp : IsCompact (stdSimplex ℝ (Fin (d + 1))) := isCompact_stdSimplex ℝ (Fin (d + 1))
  obtain ⟨x, hx_mem, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun N => hp_mem N 0)
  refine ⟨x, hx_mem, fun i => ?_⟩
  have hlim_i : Filter.Tendsto (fun k => p (φ k) i) Filter.atTop (nhds x) := by
    rw [Metric.tendsto_atTop] at hφ_lim ⊢
    intro ε hε
    obtain ⟨N1, hN1⟩ := hφ_lim (ε / 2) (by linarith)
    obtain ⟨N2, hN2⟩ := exists_nat_gt (4 / ε)
    refine ⟨max N1 N2, fun k hk => ?_⟩
    have hk1 : N1 ≤ k := le_of_max_le_left hk
    have hk2 : N2 ≤ k := le_of_max_le_right hk
    have h1 : dist (p (φ k) 0) x < ε / 2 := hN1 k hk1
    have h2 : dist (p (φ k) i) (p (φ k) 0) ≤ 2 / ((φ k : ℝ) + 1) := hp_dist (φ k) i 0
    have hφ_ge : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
    have hN2_le : (N2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hden : (4 / ε : ℝ) < (φ k : ℝ) + 1 := by linarith
    have hpos_den : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
    have h2' : 2 / ((φ k : ℝ) + 1) < ε / 2 := by
      rw [div_lt_div_iff₀ hpos_den (by norm_num : (0 : ℝ) < 2)]
      have hmul := mul_lt_mul_of_pos_left hden hε
      field_simp at hmul
      linarith
    calc
      dist (p (φ k) i) x ≤ dist (p (φ k) i) (p (φ k) 0) + dist (p (φ k) 0) x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  exact (hclosed i).mem_of_tendsto hlim_i (Filter.Eventually.of_forall fun k => hp_A (φ k) i)



open Finset Set


lemma affineIndependent_of_isWellSeparated_emb {n m k : ℕ} {K : Fin m → Set (OMA.S_mo_291812.Space n)}
    (hsep : OMA.S_mo_291812.IsWellSeparated K) (e : Fin k ↪ Fin m) {q : Fin k → OMA.S_mo_291812.Space n}
    (hq : ∀ i, q i ∈ K (e i)) :
    AffineIndependent ℝ q := by
  by_contra hnot
  obtain ⟨I, x, hxI, hxIc⟩ := Convex.radon_partition hnot
  let J : Set (Fin m) := e '' I
  have hsub1 : q '' I ⊆ ⋃ j : J, K j.val := by
    rintro _ ⟨i, hi, rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨e i, ⟨i, hi, rfl⟩⟩, hq i⟩
  have hsub2 : q '' Iᶜ ⊆ ⋃ j : (Jᶜ : Set (Fin m)), K j.val := by
    rintro _ ⟨i, hi, rfl⟩
    have hei : e i ∉ J := by
      rintro ⟨i', hi', hEq⟩
      exact hi (e.injective hEq ▸ hi')
    exact Set.mem_iUnion.mpr ⟨⟨e i, hei⟩, hq i⟩
  exact Set.disjoint_left.mp (hsep J)
    (convexHull_mono hsub1 hxI) (convexHull_mono hsub2 hxIc)

lemma card_le_add_one_of_isWellSeparated {n m : ℕ} {K : Fin m → Set (OMA.S_mo_291812.Space n)}
    (hK : ∀ i : Fin m, (K i).Nonempty) (hsep : OMA.S_mo_291812.IsWellSeparated K) :
    m ≤ n + 1 := by
  by_cases hm : m = 0
  · omega
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    choose p hp using hK
    have hind : AffineIndependent ℝ p :=
      affineIndependent_of_isWellSeparated_emb hsep (Function.Embedding.refl (Fin m)) hp
    have hcard : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1 = Fintype.card (Fin m) :=
      hind.finrank_vectorSpan_add_one
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) ≤ Module.finrank ℝ (OMA.S_mo_291812.Space n) :=
      Submodule.finrank_le _
    rw [finrank_euclideanSpace_fin] at hle
    rw [Fintype.card_fin] at hcard
    omega

lemma isCompact_convexJoin {n : ℕ} {s t : Set (OMA.S_mo_291812.Space n)}
    (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (convexJoin ℝ s t) := by
  have hEq : convexJoin ℝ s t =
      (fun p : ℝ × OMA.S_mo_291812.Space n × OMA.S_mo_291812.Space n => (1 - p.1) • p.2.1 + p.1 • p.2.2) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ (s ×ˢ t)) := by
    ext x
    simp only [mem_convexJoin, mem_image, mem_prod, Set.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨a, ha, b, hb, u, v, hu, hv, huv, rfl⟩
      refine ⟨v, a, b, ⟨⟨hv, by linarith⟩, ha, hb⟩, ?_⟩
      have hu' : 1 - v = u := by linarith
      rw [hu']
    · rintro ⟨r, a, b, ⟨⟨hr0, hr1⟩, ha, hb⟩, rfl⟩
      exact ⟨a, ha, b, hb, 1 - r, r, by linarith, hr0, by ring, rfl⟩
  rw [hEq]
  refine (isCompact_Icc.prod (hs.prod ht)).image ?_
  fun_prop

lemma isCompact_convexHull_biUnion {n m : ℕ} {K : Fin m → Set (OMA.S_mo_291812.Space n)}
    (hK : ∀ i : Fin m, Convex ℝ (K i) ∧ IsCompact (K i) ∧ (K i).Nonempty)
    (S : Finset (Fin m)) :
    IsCompact (convexHull ℝ (⋃ i ∈ S, K i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S ha ih =>
    have hU : (⋃ i ∈ insert a S, K i) = K a ∪ ⋃ i ∈ S, K i := by
      ext x; simp
    rw [hU]
    by_cases hS : S = ∅
    · subst hS
      simp [(hK a).1.convexHull_eq, (hK a).2.1]
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hne1 : (K a).Nonempty := (hK a).2.2
      have hne2 : (⋃ i ∈ S, K i).Nonempty := by
        obtain ⟨y, hy⟩ := (hK b).2.2
        exact ⟨y, Set.mem_biUnion hb hy⟩
      rw [convexHull_union hne1 hne2, (hK a).1.convexHull_eq]
      exact isCompact_convexJoin (hK a).2.1 ih

lemma isCompact_hullOf {n m : ℕ} {K : Fin m → Set (OMA.S_mo_291812.Space n)}
    (hK : ∀ i : Fin m, Convex ℝ (K i) ∧ IsCompact (K i) ∧ (K i).Nonempty)
    (I : Set (Fin m)) :
    IsCompact (OMA.S_mo_291812.hullOf K I) := by
  classical
  have hEq : (⋃ i : I, K i.val) = ⋃ i ∈ I.toFinset, K i := by
    ext x
    simp
  unfold OMA.S_mo_291812.hullOf
  rw [hEq]
  exact isCompact_convexHull_biUnion hK I.toFinset

noncomputable def suppFunc {n : ℕ} (S : Set (OMA.S_mo_291812.Space n)) (L : OMA.S_mo_291812.Space n →L[ℝ] ℝ) : ℝ :=
  sSup (L '' S)

lemma suppFunc_attained {n : ℕ} {S : Set (OMA.S_mo_291812.Space n)} (hcomp : IsCompact S) (hne : S.Nonempty)
    (L : OMA.S_mo_291812.Space n →L[ℝ] ℝ) :
    ∃ x ∈ S, L x = suppFunc S L := by
  obtain ⟨x, hxS, hmax⟩ := hcomp.exists_isMaxOn hne L.continuous.continuousOn
  refine ⟨x, hxS, ?_⟩
  have hG : IsGreatest (L '' S) (L x) := ⟨Set.mem_image_of_mem L hxS, by
    rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  exact hG.csSup_eq.symm

lemma le_suppFunc {n : ℕ} {S : Set (OMA.S_mo_291812.Space n)} (hcomp : IsCompact S)
    (L : OMA.S_mo_291812.Space n →L[ℝ] ℝ) {x : OMA.S_mo_291812.Space n} (hx : x ∈ S) :
    L x ≤ suppFunc S L := by
  have hbdd : BddAbove (L '' S) := (hcomp.image L.continuous).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem L hx)

lemma suppFunc_lt_of_forall_lt {n : ℕ} {S : Set (OMA.S_mo_291812.Space n)} (hcomp : IsCompact S) (hne : S.Nonempty)
    (L : OMA.S_mo_291812.Space n →L[ℝ] ℝ) {t : ℝ} (hlt : ∀ x ∈ S, L x < t) :
    suppFunc S L < t := by
  obtain ⟨x, hxS, hxEq⟩ := suppFunc_attained hcomp hne L
  rw [← hxEq]
  exact hlt x hxS

lemma continuous_suppFunc {n : ℕ} {S : Set (OMA.S_mo_291812.Space n)} (hcomp : IsCompact S) (hne : S.Nonempty) :
    Continuous (suppFunc S) := by
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : OMA.S_mo_291812.Space n)
  let M : ℝ := max R 0
  have hM0 : 0 ≤ M := le_max_right R 0
  have hnorm : ∀ x ∈ S, ‖x‖ ≤ M := fun x hx => by
    have h1 : dist x 0 ≤ R := hR hx
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left R 0)
  rw [Metric.continuous_iff]
  intro L ε hε
  refine ⟨ε / (M + 1), by positivity, fun L' hdist => ?_⟩
  rw [Real.dist_eq]
  have hstep : ∀ A B : OMA.S_mo_291812.Space n →L[ℝ] ℝ, suppFunc S A - suppFunc S B ≤ M * ‖A - B‖ := by
    intro A B
    obtain ⟨x, hxS, hxA⟩ := suppFunc_attained hcomp hne A
    have hxB : B x ≤ suppFunc S B := le_suppFunc hcomp B hxS
    have h1 : A x - B x = (A - B) x := rfl
    have h2 : (A - B) x ≤ ‖(A - B) x‖ := le_abs_self _
    have h3 : ‖(A - B) x‖ ≤ ‖A - B‖ * ‖x‖ := (A - B).le_opNorm x
    have h4 : ‖A - B‖ * ‖x‖ ≤ ‖A - B‖ * M :=
      mul_le_mul_of_nonneg_left (hnorm x hxS) (norm_nonneg _)
    linarith
  have h1 := hstep L' L
  have h2 := hstep L L'
  rw [norm_sub_rev] at h2
  have habs : |suppFunc S L' - suppFunc S L| ≤ M * dist L' L := by
    rw [dist_eq_norm, abs_le]
    constructor <;> linarith
  have hMlt : M * dist L' L < (M + 1) * (ε / (M + 1)) := by
    calc
      M * dist L' L ≤ (M + 1) * dist L' L :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (M + 1) * (ε / (M + 1)) :=
        mul_lt_mul_of_pos_left hdist (by positivity)
  have hcancel : (M + 1) * (ε / (M + 1)) = ε := by
    field_simp
  linarith

lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (I : Finset ι) (hI : I.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ I, Continuous (f i)) :
    Continuous (fun x => I.inf' hI (fun i => f i x)) := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (mem_singleton_self a)
  | cons a s has hs ih =>
    have hEq : (fun x => (Finset.cons a s has).inf' (cons_nonempty has) (fun i => f i x)) =
        fun x => min (f a x) (s.inf' hs (fun i => f i x)) := by
      funext x
      exact Finset.inf'_cons hs (f := fun i => f i x)
    rw [hEq]
    exact (hf a (mem_cons_self a s)).min (ih fun i hi => hf i (mem_cons.mpr (Or.inr hi)))

lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (I : Finset ι) (hI : I.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ I, Continuous (f i)) :
    Continuous (fun x => I.sup' hI (fun i => f i x)) := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (mem_singleton_self a)
  | cons a s has hs ih =>
    have hEq : (fun x => (Finset.cons a s has).sup' (cons_nonempty has) (fun i => f i x)) =
        fun x => max (f a x) (s.sup' hs (fun i => f i x)) := by
      funext x
      exact Finset.sup'_cons hs (f := fun i => f i x)
    rw [hEq]
    exact (hf a (mem_cons_self a s)).max (ih fun i hi => hf i (mem_cons.mpr (Or.inr hi)))

lemma exists_notMem_finset_submodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset (Submodule ℝ V)) (hproper : ∀ W ∈ S, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert W S hWS ih =>
    obtain ⟨x, hx⟩ := ih fun U hU => hproper U (mem_insert_of_mem hU)
    by_cases hxW : x ∈ W
    · have hWne : W ≠ ⊤ := hproper W (mem_insert_self W S)
      have ⟨y, hyW⟩ : ∃ y : V, y ∉ W := by
        by_contra h
        push Not at h
        apply hWne
        exact top_unique fun z _ => h z
      -- Among k : Fin (S.card + 1), look at x + (k + 1 : ℝ) • y
      have hex : ∃ k : Fin (S.card + 1), ∀ U ∈ S, x + ((k.val : ℝ) + 1) • y ∉ U := by
        by_contra h
        push Not at h
        choose U hUS hmem using h
        have hlt : S.card < (Finset.univ : Finset (Fin (S.card + 1))).card := by simp
        obtain ⟨k1, _, k2, _, hne, hUeq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun k _ => hUS k)
        have hm1 : x + ((k1.val : ℝ) + 1) • y ∈ U k1 := hmem k1
        have hm2 : x + ((k2.val : ℝ) + 1) • y ∈ U k1 := hUeq ▸ hmem k2
        have hsub : (((k1.val : ℝ) + 1) - ((k2.val : ℝ) + 1)) • y ∈ U k1 := by
          have hEq : (((k1.val : ℝ) + 1) - ((k2.val : ℝ) + 1)) • y =
              (x + ((k1.val : ℝ) + 1) • y) - (x + ((k2.val : ℝ) + 1) • y) := by
            module
          rw [hEq]
          exact (U k1).sub_mem hm1 hm2
        have hcoeff : ((k1.val : ℝ) + 1) - ((k2.val : ℝ) + 1) ≠ 0 := by
          intro h0
          have hk : (k1.val : ℝ) = (k2.val : ℝ) := by linarith
          exact hne (Fin.ext (Nat.cast_injective hk))
        have hyU : y ∈ U k1 := by
          have h1 := (U k1).smul_mem (((k1.val : ℝ) + 1) - ((k2.val : ℝ) + 1))⁻¹ hsub
          rwa [inv_smul_smul₀ hcoeff] at h1
        have hxU : x ∈ U k1 := by
          have hEq : x = (x + ((k1.val : ℝ) + 1) • y) - ((k1.val : ℝ) + 1) • y := by module
          rw [hEq]
          exact (U k1).sub_mem hm1 ((U k1).smul_mem _ hyU)
        exact hx (U k1) (hUS k1) hxU
      obtain ⟨k, hk⟩ := hex
      refine ⟨x + ((k.val : ℝ) + 1) • y, fun U hU => ?_⟩
      rcases mem_insert.mp hU with rfl | hUS
      · intro hmemW
        have hsmul : ((k.val : ℝ) + 1) • y ∈ U := by
          have hEq : ((k.val : ℝ) + 1) • y = (x + ((k.val : ℝ) + 1) • y) - x := by module
          rw [hEq]
          exact U.sub_mem hmemW hxW
        have hpos : ((k.val : ℝ) + 1) ≠ 0 := by positivity
        have hy' := U.smul_mem ((k.val : ℝ) + 1)⁻¹ hsmul
        rw [inv_smul_smul₀ hpos] at hy'
        exact hyW hy'
      · exact hk U hUS
    · refine ⟨x, fun U hU => ?_⟩
      rcases mem_insert.mp hU with rfl | hUS
      · exact hxW
      · exact hx U hUS

lemma chain_card_le {n : ℕ} (C : Finset (Finset (Fin n)))
    (hne : ∀ I ∈ C, I.Nonempty)
    (hprop : ∀ I ∈ C, I ≠ Finset.univ)
    (hcomp : ∀ I ∈ C, ∀ J ∈ C, I ⊆ J ∨ J ⊆ I) :
    C.card ≤ n - 1 := by
  have hinj : Set.InjOn Finset.card (C : Set (Finset (Fin n))) := by
    intro I hI J hJ hcard
    rcases hcomp I hI J hJ with hsub | hsub
    · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    · exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
  have hsub_icc : C.image Finset.card ⊆ Finset.Icc 1 (n - 1) := by
    intro k hk
    obtain ⟨I, hI, rfl⟩ := mem_image.mp hk
    rw [Finset.mem_Icc]
    have hpos : 0 < I.card := Finset.card_pos.mpr (hne I hI)
    have hlt : I.card < n := by
      have hss : I ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (hprop I hI)
      simpa using Finset.card_lt_card hss
    omega
  calc
    C.card = (C.image Finset.card).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_le_card hsub_icc
    _ = n - 1 := by simp

def lovaszWeight {n : ℕ} (I : Finset (Fin n)) (hI : I.Nonempty) (lam : Fin n → ℝ) : ℝ :=
  max 0 (I.inf' hI lam - if h : Iᶜ.Nonempty then Iᶜ.sup' h lam else 0)

lemma continuous_lovaszWeight {n : ℕ} (I : Finset (Fin n)) (hI : I.Nonempty) :
    Continuous (lovaszWeight I hI) := by
  unfold lovaszWeight
  refine continuous_const.max ?_
  refine (continuous_finset_inf' I hI (fun i (lam : Fin n → ℝ) => lam i)
    (fun i _ => continuous_apply i)).sub ?_
  split_ifs with h
  · exact continuous_finset_sup' Iᶜ h (fun i (lam : Fin n → ℝ) => lam i) (fun i _ => continuous_apply i)
  · exact continuous_const

lemma lovaszWeight_nonneg {n : ℕ} (I : Finset (Fin n)) (hI : I.Nonempty) (lam : Fin n → ℝ) :
    0 ≤ lovaszWeight I hI lam :=
  le_max_left _ _

lemma lovaszWeight_pos_comparable {n : ℕ} {I J : Finset (Fin n)}
    (hI : I.Nonempty) (hJ : J.Nonempty) {lam : Fin n → ℝ}
    (hwI : 0 < lovaszWeight I hI lam) (hwJ : 0 < lovaszWeight J hJ lam) :
    I ⊆ J ∨ J ⊆ I := by
  by_contra h
  push Not at h
  obtain ⟨hIJ, hJI⟩ := h
  rw [Finset.not_subset] at hIJ hJI
  obtain ⟨a, haI, haJ⟩ := hIJ
  obtain ⟨b, hbJ, hbI⟩ := hJI
  have hIc : Iᶜ.Nonempty := ⟨b, mem_compl.mpr hbI⟩
  have hJc : Jᶜ.Nonempty := ⟨a, mem_compl.mpr haJ⟩
  unfold lovaszWeight at hwI hwJ
  rw [dif_pos hIc, lt_max_iff] at hwI
  rw [dif_pos hJc, lt_max_iff] at hwJ
  have h1 : Iᶜ.sup' hIc lam < I.inf' hI lam := by
    rcases hwI with h0 | h0
    · exact absurd h0 (lt_irrefl 0)
    · linarith
  have h2 : Jᶜ.sup' hJc lam < J.inf' hJ lam := by
    rcases hwJ with h0 | h0
    · exact absurd h0 (lt_irrefl 0)
    · linarith
  have hab : lam b < lam a :=
    calc lam b ≤ Iᶜ.sup' hIc lam := Finset.le_sup' lam (mem_compl.mpr hbI)
      _ < I.inf' hI lam := h1
      _ ≤ lam a := Finset.inf'_le lam haI
  have hba : lam a < lam b :=
    calc lam a ≤ Jᶜ.sup' hJc lam := Finset.le_sup' lam (mem_compl.mpr haJ)
      _ < J.inf' hJ lam := h2
      _ ≤ lam b := Finset.inf'_le lam hbJ
  linarith

lemma lovaszWeight_pos_subset_support {n : ℕ} {I : Finset (Fin n)} (hI : I.Nonempty)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hw : 0 < lovaszWeight I hI lam) :
    ∀ i ∈ I, 0 < lam i := by
  intro i hi
  unfold lovaszWeight at hw
  rw [lt_max_iff] at hw
  have hdiff : (if h : Iᶜ.Nonempty then Iᶜ.sup' h lam else 0) < I.inf' hI lam := by
    rcases hw with h0 | h0
    · exact absurd h0 (lt_irrefl 0)
    · linarith
  have h0le : 0 ≤ (if h : Iᶜ.Nonempty then Iᶜ.sup' h lam else 0) := by
    split_ifs with h
    · obtain ⟨b, hb⟩ := h
      exact (hlam b).trans (Finset.le_sup' lam hb)
    · exact le_refl 0
  have hle : I.inf' hI lam ≤ lam i := Finset.inf'_le lam hi
  linarith

lemma exists_max_set_lovaszWeight_pos {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : lam ∈ stdSimplex ℝ (Fin n)) :
    ∃ (I0 : Finset (Fin n)) (hI0 : I0.Nonempty),
      0 < lovaszWeight I0 hI0 lam ∧
      (∀ i ∈ I0, 0 < lam i) ∧
      (∀ (I : Finset (Fin n)) (hI : I.Nonempty), 0 < lovaszWeight I hI lam → I0 ⊆ I) := by
  classical
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  let M : ℝ := Finset.univ.sup' huniv lam
  have hMpos : 0 < M := by
    by_contra hM
    push Not at hM
    have hsum : ∑ i : Fin n, lam i ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      exact (Finset.le_sup' lam (mem_univ i)).trans hM
    linarith [hlam.2]
  let I0 : Finset (Fin n) := Finset.univ.filter fun i => lam i = M
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' huniv lam
  have hI0 : I0.Nonempty := ⟨i0, mem_filter.mpr ⟨mem_univ i0, hi0.symm⟩⟩
  have hinfI0 : I0.inf' hI0 lam = M := by
    apply le_antisymm
    · exact (Finset.inf'_le lam (mem_filter.mpr ⟨mem_univ i0, hi0.symm⟩)).trans hi0.symm.le
    · rw [Finset.le_inf'_iff]
      intro i hi
      exact (mem_filter.mp hi).2.ge
  have hw0 : 0 < lovaszWeight I0 hI0 lam := by
    unfold lovaszWeight
    rw [hinfI0, lt_max_iff]
    right
    split_ifs with hIc
    · obtain ⟨j, hj, hjEq⟩ := Finset.exists_mem_eq_sup' hIc lam
      rw [hjEq]
      have hjle : lam j ≤ M := Finset.le_sup' lam (mem_univ j)
      have hjne : lam j ≠ M := fun hEq => (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ j, hEq⟩)
      have : lam j < M := lt_of_le_of_ne hjle hjne
      linarith
    · linarith
  refine ⟨I0, hI0, hw0, fun i hi => by rw [(mem_filter.mp hi).2]; exact hMpos, ?_⟩
  intro I hI hwI a haI0
  by_contra haI
  have hIc : Iᶜ.Nonempty := ⟨a, mem_compl.mpr haI⟩
  unfold lovaszWeight at hwI
  rw [dif_pos hIc, lt_max_iff] at hwI
  have hdiff : Iᶜ.sup' hIc lam < I.inf' hI lam := by
    rcases hwI with h0 | h0
    · exact absurd h0 (lt_irrefl 0)
    · linarith
  have ⟨b, hbI⟩ := hI
  have h1 : M ≤ Iᶜ.sup' hIc lam := by
    rw [← (mem_filter.mp haI0).2]
    exact Finset.le_sup' lam (mem_compl.mpr haI)
  have h2 : I.inf' hI lam ≤ M :=
    (Finset.inf'_le lam hbI).trans (Finset.le_sup' lam (mem_univ b))
  linarith

lemma finrank_exposed_face {n m : ℕ} {K : Fin m → Set (OMA.S_mo_291812.Space n)} (hn : 0 < n)
    (e : Fin n ↪ Fin m) (L : OMA.S_mo_291812.Space n →L[ℝ] ℝ) (c : ℝ) (q : Fin n → OMA.S_mo_291812.Space n)
    (hLne : L ≠ 0)
    (hqK : ∀ i : Fin n, q i ∈ K (e i))
    (hqL : ∀ i : Fin n, L (q i) = c)
    (hq_ind : AffineIndependent ℝ q) :
    Module.finrank ℝ
      (affineSpan ℝ (OMA.S_mo_291812.hullOf K Set.univ ∩ {x | L x = c})).direction = n - 1 := by
  let F : Set (OMA.S_mo_291812.Space n) := OMA.S_mo_291812.hullOf K Set.univ ∩ {x | L x = c}
  have hqF : Set.range q ⊆ F := by
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, hqL i⟩
    apply subset_convexHull ℝ
    exact Set.mem_iUnion.mpr ⟨⟨e i, Set.mem_univ _⟩, hqK i⟩
  have hlow : n - 1 ≤ Module.finrank ℝ (affineSpan ℝ F).direction := by
    rw [direction_affineSpan]
    have hsub : vectorSpan ℝ (Set.range q) ≤ vectorSpan ℝ F := vectorSpan_mono ℝ hqF
    have hcard : Fintype.card (Fin n) = (n - 1) + 1 := by rw [Fintype.card_fin]; omega
    have hq_rank : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) = n - 1 :=
      hq_ind.finrank_vectorSpan hcard
    rw [← hq_rank]
    exact Submodule.finrank_mono hsub
  have hhigh : Module.finrank ℝ (affineSpan ℝ F).direction ≤ n - 1 := by
    rw [direction_affineSpan]
    have hsub : vectorSpan ℝ F ≤ LinearMap.ker L.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, ContinuousLinearMap.coe_coe,
        map_sub, hx.2, hy.2, sub_self]
    have hker_rank : Module.finrank ℝ (LinearMap.ker L.toLinearMap) = n - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
      rw [finrank_euclideanSpace_fin] at hrn
      have hrange_pos : 0 < Module.finrank ℝ (LinearMap.range L.toLinearMap) := by
        have hne_bot : LinearMap.range L.toLinearMap ≠ ⊥ := by
          intro hbot
          apply hLne
          ext x
          have hx : L.toLinearMap x ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ LinearMap.mem_range_self _ x
          simpa using hx
        exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne_bot)
      have hrange_le : Module.finrank ℝ (LinearMap.range L.toLinearMap) ≤ 1 := by
        calc Module.finrank ℝ (LinearMap.range L.toLinearMap)
            ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
          _ = 1 := Module.finrank_self ℝ
      omega
    rw [← hker_rank]
    exact Submodule.finrank_mono hsub
  exact le_antisymm hhigh hlow

lemma exists_supporting_hyperplane
    (hkkm : ∀ (d : ℕ) (A : Fin (d + 1) → Set (Fin (d + 1) → ℝ)),
      (∀ i, IsClosed (A i)) →
      (∀ x ∈ stdSimplex ℝ (Fin (d + 1)), ∃ i : Fin (d + 1), x i ≠ 0 ∧ x ∈ A i) →
      ∃ x ∈ stdSimplex ℝ (Fin (d + 1)), ∀ i : Fin (d + 1), x ∈ A i)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {K : Fin m → Set (OMA.S_mo_291812.Space n)}
    (hK : ∀ i : Fin m, Convex ℝ (K i) ∧ IsCompact (K i) ∧ (K i).Nonempty)
    (hsep : OMA.S_mo_291812.IsWellSeparated K)
    (e : Fin n ↪ Fin m) :
    ∃ (L : OMA.S_mo_291812.Space n →L[ℝ] ℝ) (c : ℝ) (q : Fin n → OMA.S_mo_291812.Space n), L ≠ 0 ∧
      (∀ x ∈ OMA.S_mo_291812.hullOf K Set.univ, L x ≤ c) ∧
      (∀ i : Fin n, q i ∈ K (e i) ∧ L (q i) = c) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  let Iset : Finset (Fin (d + 1)) → Set (Fin m) := fun I => e '' (I : Set (Fin (d + 1)))
  -- For every subset I, get Hahn-Banach separator between OMA.S_mo_291812.hullOf K (Iset I)ᶜ and OMA.S_mo_291812.hullOf K (Iset I).
  have hHB : ∀ I : Finset (Fin (d + 1)),
      ∃ (f : OMA.S_mo_291812.Space (d + 1) →L[ℝ] ℝ) (t : ℝ),
        (∀ j : Fin m, j ∉ Iset I → ∀ y ∈ K j, f y < t) ∧
        (∀ i ∈ I, ∀ x ∈ K (e i), t < f x) := by
    intro I
    have hs1 : Convex ℝ (OMA.S_mo_291812.hullOf K (Iset I)ᶜ) := convex_convexHull ℝ _
    have hs2 : IsCompact (OMA.S_mo_291812.hullOf K (Iset I)ᶜ) := isCompact_hullOf hK (Iset I)ᶜ
    have ht1 : Convex ℝ (OMA.S_mo_291812.hullOf K (Iset I)) := convex_convexHull ℝ _
    have ht2 : IsClosed (OMA.S_mo_291812.hullOf K (Iset I)) := (isCompact_hullOf hK (Iset I)).isClosed
    have hdisj : Disjoint (OMA.S_mo_291812.hullOf K (Iset I)ᶜ) (OMA.S_mo_291812.hullOf K (Iset I)) := (hsep (Iset I)).symm
    obtain ⟨f, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed hs1 hs2 ht1 ht2 hdisj
    refine ⟨f, u, ?_, ?_⟩
    · intro j hj y hy
      exact hu y (subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hy⟩))
    · intro i hi x hx
      have hx_mem : x ∈ OMA.S_mo_291812.hullOf K (Iset I) :=
        subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨⟨e i, ⟨i, hi, rfl⟩⟩, hx⟩)
      exact huv.trans (hv x hx_mem)
  choose fBase tBase hfBase_out hfBase_in using hHB
  -- Chains of nonempty proper subsets of Fin (d + 1).
  let chains : Finset (Finset (Finset (Fin (d + 1)))) :=
    Finset.univ.filter fun C =>
      (∀ I ∈ C, I.Nonempty ∧ I ≠ Finset.univ) ∧
      (∀ I ∈ C, ∀ J ∈ C, I ⊆ J ∨ J ⊆ I)
  let chainSpan : Finset (Finset (Fin (d + 1))) → Submodule ℝ (OMA.S_mo_291812.Space (d + 1) →L[ℝ] ℝ) :=
    fun C => Submodule.span ℝ (fBase '' (C : Set (Finset (Fin (d + 1)))))
  have hproper : ∀ W ∈ chains.image chainSpan, W ≠ ⊤ := by
    intro W hW
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hW
    have hCprop := (mem_filter.mp hC).2
    have hcardC : C.card ≤ (d + 1) - 1 :=
      chain_card_le C (fun I hI => (hCprop.1 I hI).1)
        (fun I hI => (hCprop.1 I hI).2) hCprop.2
    have hfin_dual : Module.finrank ℝ (OMA.S_mo_291812.Space (d + 1) →L[ℝ] ℝ) = d + 1 := by
      have h1 := (InnerProductSpace.toDual ℝ (OMA.S_mo_291812.Space (d + 1))).toLinearEquiv.finrank_eq
      rw [finrank_euclideanSpace_fin] at h1
      exact h1.symm
    have hfin_le : Module.finrank ℝ (chainSpan C) ≤ (C.image fBase).card := by
      have hEq : fBase '' (C : Set (Finset (Fin (d + 1)))) =
          ((C.image fBase : Finset (OMA.S_mo_291812.Space (d + 1) →L[ℝ] ℝ)) : Set (OMA.S_mo_291812.Space (d + 1) →L[ℝ] ℝ)) := by
        simp
      rw [show chainSpan C = Submodule.span ℝ (fBase '' (C : Set (Finset (Fin (d + 1))))) from rfl,
        hEq]
      exact (finrank_span_le_card _).trans (by simp)
    have hfin_lt : Module.finrank ℝ (chainSpan C) < Module.finrank ℝ (OMA.S_mo_291812.Space (d + 1) →L[ℝ] ℝ) := by
      have hle2 : (C.image fBase).card ≤ C.card := Finset.card_image_le
      omega
    intro htop
    rw [htop, finrank_top] at hfin_lt
    exact lt_irrefl _ hfin_lt
  obtain ⟨fTop, hfTop⟩ := exists_notMem_finset_submodule (chains.image chainSpan) hproper
  let fFinal : Finset (Fin (d + 1)) → (OMA.S_mo_291812.Space (d + 1) →L[ℝ] ℝ) := fun I =>
    if I = Finset.univ ∧ ¬ (Iset Finset.univ)ᶜ.Nonempty then fTop else fBase I
  let Lmap : (Fin (d + 1) → ℝ) → (OMA.S_mo_291812.Space (d + 1) →L[ℝ] ℝ) := fun lam =>
    ∑ I : {I : Finset (Fin (d + 1)) // I.Nonempty}, lovaszWeight I.1 I.2 lam • fFinal I.1
  have hLmap_cont : Continuous Lmap := by
    refine continuous_finsetSum Finset.univ fun I _ => ?_
    exact (continuous_lovaszWeight I.1 I.2).smul continuous_const
  have hm_pos : 0 < m := by omega
  have hmuniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, mem_univ _⟩
  let hmax : (OMA.S_mo_291812.Space (d + 1) →L[ℝ] ℝ) → ℝ := fun L =>
    Finset.univ.sup' hmuniv fun j => suppFunc (K j) L
  have hhmax_cont : Continuous hmax :=
    continuous_finset_sup' Finset.univ hmuniv (fun j L => suppFunc (K j) L)
      (fun j _ => continuous_suppFunc (hK j).2.1 (hK j).2.2)
  let A : Fin (d + 1) → Set (Fin (d + 1) → ℝ) := fun i =>
    {lam | suppFunc (K (e i)) (Lmap lam) = hmax (Lmap lam)}
  have hA_closed : ∀ i, IsClosed (A i) := fun i =>
    isClosed_eq ((continuous_suppFunc (hK (e i)).2.1 (hK (e i)).2.2).comp hLmap_cont)
      (hhmax_cont.comp hLmap_cont)
  -- Helper: strict separation along Lmap when every positive-weight I avoids j and uses fBase.
  have hsep_along : ∀ (lam : Fin (d + 1) → ℝ) (hlam : lam ∈ stdSimplex ℝ (Fin (d + 1)))
      (j : Fin m)
      (hj_avoid : ∀ (I : Finset (Fin (d + 1))) (hI : I.Nonempty),
        0 < lovaszWeight I hI lam → j ∉ Iset I ∧ fFinal I = fBase I),
      ∃ i0 : Fin (d + 1), 0 < lam i0 ∧
        ∀ x ∈ K (e i0), ∀ y ∈ K j, Lmap lam y < Lmap lam x := by
    intro lam hlam j hj_avoid
    obtain ⟨I0, hI0, hw0, hI0_pos, hI0_sub⟩ :=
      exists_max_set_lovaszWeight_pos (Nat.succ_pos d) hlam
    have ⟨i0, hi0⟩ := hI0
    refine ⟨i0, hI0_pos i0 hi0, fun x hx y hy => ?_⟩
    let T : ℝ := ∑ I : {I : Finset (Fin (d + 1)) // I.Nonempty},
      lovaszWeight I.1 I.2 lam * tBase I.1
    have hEval : ∀ z : OMA.S_mo_291812.Space (d + 1), Lmap lam z =
        ∑ I : {I : Finset (Fin (d + 1)) // I.Nonempty},
          lovaszWeight I.1 I.2 lam * (fFinal I.1 z) := by
      intro z
      simp [Lmap, smul_eq_mul]
    rw [hEval y, hEval x]
    have hlt_y : ∑ I : {I : Finset (Fin (d + 1)) // I.Nonempty},
        lovaszWeight I.1 I.2 lam * (fFinal I.1 y) < T := by
      refine Finset.sum_lt_sum (fun I _ => ?_) ⟨⟨I0, hI0⟩, mem_univ _, ?_⟩
      · have hw_nn := lovaszWeight_nonneg I.1 I.2 lam
        rcases eq_or_lt_of_le hw_nn with hwz | hwpos
        · simp [← hwz]
        · obtain ⟨hj_out, hfEq⟩ := hj_avoid I.1 I.2 hwpos
          rw [hfEq]
          exact (mul_lt_mul_of_pos_left (hfBase_out I.1 j hj_out y hy) hwpos).le
      · obtain ⟨hj_out, hfEq⟩ := hj_avoid I0 hI0 hw0
        rw [hfEq]
        exact mul_lt_mul_of_pos_left (hfBase_out I0 j hj_out y hy) hw0
    have hlt_x : T < ∑ I : {I : Finset (Fin (d + 1)) // I.Nonempty},
        lovaszWeight I.1 I.2 lam * (fFinal I.1 x) := by
      refine Finset.sum_lt_sum (fun I _ => ?_) ⟨⟨I0, hI0⟩, mem_univ _, ?_⟩
      · have hw_nn := lovaszWeight_nonneg I.1 I.2 lam
        rcases eq_or_lt_of_le hw_nn with hwz | hwpos
        · simp [← hwz]
        · obtain ⟨_, hfEq⟩ := hj_avoid I.1 I.2 hwpos
          rw [hfEq]
          have hi0I : i0 ∈ I.1 := hI0_sub I.1 I.2 hwpos hi0
          exact (mul_lt_mul_of_pos_left (hfBase_in I.1 i0 hi0I x hx) hwpos).le
      · obtain ⟨_, hfEq⟩ := hj_avoid I0 hI0 hw0
        rw [hfEq]
        exact mul_lt_mul_of_pos_left (hfBase_in I0 i0 hi0 x hx) hw0
    exact hlt_y.trans hlt_x
  -- Verify the KKM covering condition
  have hA_cover : ∀ lam ∈ stdSimplex ℝ (Fin (d + 1)),
      ∃ i : Fin (d + 1), lam i ≠ 0 ∧ lam ∈ A i := by
    intro lam hlam
    obtain ⟨jmax, _, hjmax_eq⟩ :=
      Finset.exists_mem_eq_sup' hmuniv (fun j => suppFunc (K j) (Lmap lam))
    by_contra hnot
    push Not at hnot
    have hj_avoid : ∀ (I : Finset (Fin (d + 1))) (hI : I.Nonempty),
        0 < lovaszWeight I hI lam → jmax ∉ Iset I ∧ fFinal I = fBase I := by
      intro I hI hwpos
      have hnot_in : jmax ∉ Iset I := by
        rintro ⟨i, hiI, hei⟩
        have hpos_i : 0 < lam i := lovaszWeight_pos_subset_support hI hlam.1 hwpos i hiI
        have hne_i : lam i ≠ 0 := ne_of_gt hpos_i
        have hnotA := hnot i hne_i
        apply hnotA
        change suppFunc (K (e i)) (Lmap lam) = hmax (Lmap lam)
        rw [hei]
        exact hjmax_eq.symm
      refine ⟨hnot_in, ?_⟩
      dsimp only [fFinal]
      split_ifs with hcond
      · exfalso
        exact hcond.2 ⟨jmax, hcond.1 ▸ hnot_in⟩
      · rfl
    obtain ⟨i0, _, hstrict⟩ := hsep_along lam hlam jmax hj_avoid
    obtain ⟨x0, hx0⟩ := (hK (e i0)).2.2
    obtain ⟨y0, hy0, hy0_eq⟩ := suppFunc_attained (hK jmax).2.1 (hK jmax).2.2 (Lmap lam)
    have hlt1 : suppFunc (K jmax) (Lmap lam) < Lmap lam x0 := by
      rw [← hy0_eq]; exact hstrict x0 hx0 y0 hy0
    have hle1 : Lmap lam x0 ≤ suppFunc (K (e i0)) (Lmap lam) :=
      le_suppFunc (hK (e i0)).2.1 (Lmap lam) hx0
    have hle2 : suppFunc (K (e i0)) (Lmap lam) ≤ hmax (Lmap lam) :=
      Finset.le_sup' (fun j => suppFunc (K j) (Lmap lam)) (mem_univ (e i0))
    linarith [hjmax_eq]
  -- Apply KKM!
  obtain ⟨lam, hlam_mem, hlam_all⟩ := hkkm d A hA_closed hA_cover
  -- Prove Lmap lam ≠ 0
  have hLne : Lmap lam ≠ 0 := by
    by_cases hcompl : (Iset Finset.univ)ᶜ.Nonempty
    · obtain ⟨j0, hj0⟩ := hcompl
      have hj_avoid : ∀ (I : Finset (Fin (d + 1))) (hI : I.Nonempty),
          0 < lovaszWeight I hI lam → j0 ∉ Iset I ∧ fFinal I = fBase I := by
        intro I _ _
        refine ⟨fun hmem => hj0 ?_, ?_⟩
        · rcases hmem with ⟨i, _, rfl⟩; exact ⟨i, mem_univ i, rfl⟩
        · dsimp only [fFinal]; split_ifs with hcond
          · exact absurd ⟨j0, hj0⟩ hcond.2
          · rfl
      obtain ⟨i0, _, hstrict⟩ := hsep_along lam hlam_mem j0 hj_avoid
      obtain ⟨x0, hx0⟩ := (hK (e i0)).2.2
      obtain ⟨y0, hy0⟩ := (hK j0).2.2
      intro h0
      have hlt := hstrict x0 hx0 y0 hy0
      rw [h0] at hlt
      simp at hlt
    · -- m = n case: split on whether lovaszWeight Finset.univ > 0
      have huniv_ne : (Finset.univ : Finset (Fin (d + 1))).Nonempty := ⟨0, mem_univ 0⟩
      have hw_nn := lovaszWeight_nonneg Finset.univ huniv_ne lam
      rcases eq_or_lt_of_le hw_nn with hw0 | hwpos
      · -- lovaszWeight univ = 0 => some coordinate lam k = 0
        have hex0 : ∃ k : Fin (d + 1), lam k = 0 := by
          have hinf : Finset.univ.inf' huniv_ne lam ≤ 0 := by
            have h1 : lovaszWeight Finset.univ huniv_ne lam =
                max 0 (Finset.univ.inf' huniv_ne lam - 0) := by
              unfold lovaszWeight
              have hemp : ¬ (Finset.univ : Finset (Fin (d + 1)))ᶜ.Nonempty := by simp
              rw [dif_neg hemp]
            rw [← hw0, sub_zero] at h1
            have hle := le_max_right (0 : ℝ) (Finset.univ.inf' huniv_ne lam)
            linarith
          obtain ⟨k, _, hkEq⟩ := Finset.exists_mem_eq_inf' huniv_ne lam
          have hk0 : 0 ≤ lam k := hlam_mem.1 k
          exact ⟨k, by linarith⟩
        obtain ⟨k, hk0⟩ := hex0
        have hj_avoid : ∀ (I : Finset (Fin (d + 1))) (hI : I.Nonempty),
            0 < lovaszWeight I hI lam → e k ∉ Iset I ∧ fFinal I = fBase I := by
          intro I hI hwI
          have hk_notin : k ∉ I := fun hkI => by
            have hpos := lovaszWeight_pos_subset_support hI hlam_mem.1 hwI k hkI
            linarith
          refine ⟨?_, ?_⟩
          · rintro ⟨i, hiI, hei⟩
            exact hk_notin (e.injective hei ▸ hiI)
          · dsimp only [fFinal]
            split_ifs with hcond
            · exfalso; exact hk_notin (hcond.1 ▸ mem_univ k)
            · rfl
        obtain ⟨i0, _, hstrict⟩ := hsep_along lam hlam_mem (e k) hj_avoid
        obtain ⟨x0, hx0⟩ := (hK (e i0)).2.2
        obtain ⟨y0, hy0⟩ := (hK (e k)).2.2
        intro h0
        have hlt := hstrict x0 hx0 y0 hy0
        rw [h0] at hlt
        simp at hlt
      · -- lovaszWeight univ > 0 => fTop avoids chainSpan C
        intro h0
        let C : Finset (Finset (Fin (d + 1))) :=
          Finset.univ.filter fun I =>
            ∃ hI : I.Nonempty, I ≠ Finset.univ ∧ 0 < lovaszWeight I hI lam
        have hC_mem : C ∈ chains := by
          refine mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_⟩⟩
          · intro I hI
            obtain ⟨hIne, hIprop, _⟩ := (mem_filter.mp hI).2
            exact ⟨hIne, hIprop⟩
          · intro I hI J hJ
            obtain ⟨hIne, _, hwI⟩ := (mem_filter.mp hI).2
            obtain ⟨hJne, _, hwJ⟩ := (mem_filter.mp hJ).2
            exact lovaszWeight_pos_comparable hIne hJne hwI hwJ
        let uIdx : {I : Finset (Fin (d + 1)) // I.Nonempty} := ⟨Finset.univ, huniv_ne⟩
        have hsplit : Lmap lam = lovaszWeight Finset.univ huniv_ne lam • fTop +
            ∑ I ∈ Finset.univ.erase uIdx, lovaszWeight I.1 I.2 lam • fBase I.1 := by
          dsimp only [Lmap]
          rw [← Finset.add_sum_erase _ _ (mem_univ uIdx)]
          congr 1
          · dsimp only [fFinal, uIdx]
            simp [hcompl]
          · refine Finset.sum_congr rfl fun I hI => ?_
            have hIne : I.1 ≠ Finset.univ := fun hEq =>
              (mem_erase.mp hI).1 (Subtype.ext hEq)
            dsimp only [fFinal]
            simp [hIne]
        have hsum_mem : (∑ I ∈ Finset.univ.erase uIdx, lovaszWeight I.1 I.2 lam • fBase I.1) ∈
            chainSpan C := by
          refine Submodule.sum_mem _ fun I hI => ?_
          have hIne : I.1 ≠ Finset.univ := fun hEq =>
            (mem_erase.mp hI).1 (Subtype.ext hEq)
          rcases eq_or_lt_of_le (lovaszWeight_nonneg I.1 I.2 lam) with hwz | hwI
          · rw [← hwz, zero_smul]; exact Submodule.zero_mem _
          · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            exact ⟨I.1, mem_filter.mpr ⟨mem_univ _, ⟨I.2, hIne, hwI⟩⟩, rfl⟩
        have hfTop_mem : fTop ∈ chainSpan C := by
          have h1 : lovaszWeight Finset.univ huniv_ne lam • fTop =
              - (∑ I ∈ Finset.univ.erase uIdx, lovaszWeight I.1 I.2 lam • fBase I.1) := by
            rw [hsplit] at h0
            exact eq_neg_of_add_eq_zero_left h0
          have h2 : lovaszWeight Finset.univ huniv_ne lam • fTop ∈ chainSpan C := by
            rw [h1]; exact Submodule.neg_mem _ hsum_mem
          have h3 := Submodule.smul_mem (chainSpan C) (lovaszWeight Finset.univ huniv_ne lam)⁻¹ h2
          rwa [inv_smul_smul₀ (ne_of_gt hwpos)] at h3
        exact hfTop (chainSpan C) (mem_image_of_mem chainSpan hC_mem) hfTop_mem
  -- Extract c and q!
  let L := Lmap lam
  let c := hmax L
  have hle_hull : ∀ x ∈ OMA.S_mo_291812.hullOf K Set.univ, L x ≤ c := by
    have hsub : OMA.S_mo_291812.hullOf K Set.univ ⊆ {x : OMA.S_mo_291812.Space (d + 1) | L x ≤ c} := by
      apply convexHull_min
      · rintro x hx
        obtain ⟨⟨j, _⟩, hxj⟩ := Set.mem_iUnion.mp hx
        exact (le_suppFunc (hK j).2.1 L hxj).trans
          (Finset.le_sup' (fun j => suppFunc (K j) L) (mem_univ j))
      · intro x hx y hy a b ha hb hab
        have hx' : L x ≤ c := hx
        have hy' : L y ≤ c := hy
        show L (a • x + b • y) ≤ c
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc a * L x + b * L y ≤ a * c + b * c :=
            add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
          _ = (a + b) * c := by ring
          _ = c := by rw [hab, one_mul]
    exact fun x hx => hsub hx
  have hex_q : ∀ i : Fin (d + 1), ∃ qi ∈ K (e i), L qi = c := by
    intro i
    obtain ⟨qi, hqi, hqi_eq⟩ := suppFunc_attained (hK (e i)).2.1 (hK (e i)).2.2 L
    refine ⟨qi, hqi, hqi_eq.trans ?_⟩
    exact hlam_all i
  choose q hqK hqL using hex_q
  exact ⟨L, c, q, hLne, hle_hull, fun i => ⟨hqK i, hqL i⟩⟩


end MO291812Proof

theorem OMA.solution : type_of% @OMA.S_mo_291812.main := by
  intro n m K hn hnm hK hsep
  have hK_ne : ∀ i : Fin m, Convex ℝ (K i) ∧ IsCompact (K i) ∧ (K i).Nonempty :=
    fun i => ⟨(hK i).1, (hK i).2.1, (hK i).2.2.mono interior_subset⟩
  refine ⟨MO291812Proof.card_le_add_one_of_isWellSeparated (fun i => (hK_ne i).2.2) hsep, ?_⟩
  intro e
  obtain ⟨L, c, q, hLne, hle, hq⟩ :=
    MO291812Proof.exists_supporting_hyperplane
      (fun d A hcl hcov => MO291812Proof.kkm_lemma A hcl hcov)
      hn hnm hK_ne hsep e
  have hq_ind : AffineIndependent ℝ q :=
    MO291812Proof.affineIndependent_of_isWellSeparated_emb hsep e (fun i => (hq i).1)
  have hrank := MO291812Proof.finrank_exposed_face hn e L c q hLne
    (fun i => (hq i).1) (fun i => (hq i).2) hq_ind
  exact ⟨L, c, q, hLne, hle, hq, hq_ind, hrank⟩
