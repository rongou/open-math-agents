import OMAStatements.S_mo_391410
import Mathlib

-- Problem: mo-391410
-- Upstream: https://mathoverflow.net/questions/391410
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped BigOperators


namespace OMA.Aux_mo_391410
open OMA.S_mo_391410
open Finset

section
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

def cnt (f : A → B) (b : B) : ℕ := (univ.filter (fun a => f a = b)).card

theorem sum_cnt (f : A → B) : ∑ b, cnt f b = Fintype.card A := by
  classical
  simpa [cnt] using (Finset.sum_fiberwise (univ : Finset A) f (fun _ => (1 : ℕ)))

theorem sum_cnt_pred (f : A → B) (p : B → Prop) [DecidablePred p] :
    (∑ b, if p b then cnt f b else 0) = (univ.filter (fun a => p (f a))).card := by
  classical
  rw [← Finset.sum_filter]
  simpa [cnt] using
    (Finset.sum_fiberwise_eq_sum_filter (univ : Finset A) (univ.filter p) f (fun _ => (1 : ℕ)))

omit [Fintype B] in
theorem cnt_pos (f : A → B) (b : B) : 0 < cnt f b ↔ ∃ a, f a = b := by
  classical
  simp [cnt, Finset.card_pos, Finset.Nonempty]

omit [Fintype B] in
theorem cnt_le_of_imp (f : A → B) (b : B) (p : A → Prop) [DecidablePred p]
    (h : ∀ a, f a = b → p a) : cnt f b ≤ (univ.filter p).card := by
  classical
  apply Finset.card_le_card
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, h a (mem_filter.mp ha).2⟩

omit [Fintype B] in
theorem cnt_equiv {A' B' : Type*} [Fintype A'] [Fintype B'] [DecidableEq B']
    (f : A → B) (g : A' → B') (e : A ≃ A') (r : B ≃ B')
    (h : ∀ a, g (e a) = r (f a)) (b : B) : cnt f b = cnt g (r b) := by
  classical
  unfold cnt
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun a => by rw [h]; simp))

noncomputable def permOfCnt (f g : A → B) (h : ∀ b, cnt f b = cnt g b) : A ≃ A :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight (fun b => Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]; exact h b))).trans
      (Equiv.sigmaFiberEquiv g))

omit [Fintype B] in
theorem permOfCnt_spec (f g : A → B) (h : ∀ b, cnt f b = cnt g b) (a : A) :
    g (permOfCnt f g h a) = f a := by
  classical
  unfold permOfCnt
  exact (show {x // g x = f a} from
    (Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h (f a)) :
      {x // f x = f a} ≃ {x // g x = f a}) ⟨a, rfl⟩).2

end

variable {n d : ℕ}

abbrev Label (C : FacetFamily n d) := Fin n ≃ {s // s ∈ C.1}

noncomputable def labeling (C : FacetFamily n d) : Label C := by
  classical
  exact Fintype.equivOfCardEq (by simp [C.2.1])

def inc {C : FacetFamily n d} (l : Label C) (v : Vertex n d) : FacetLabels n :=
  univ.filter (fun i => v ∈ (l i).1)

theorem mem_inc {C : FacetFamily n d} (l : Label C) (v : Vertex n d) (i : Fin n) :
    i ∈ inc l v ↔ v ∈ (l i).1 := by simp [inc]

noncomputable def prof {C : FacetFamily n d} (l : Label C) : Profile n d := by
  classical
  let f := inc l
  have hbound (T : FacetLabels n) (ht : T ≠ ∅) : cnt f T ≤ d + 1 := by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    have he : (univ.filter (fun v : Vertex n d => i ∈ f v)) = (l i).1 := by
      ext v; simp [f, mem_inc]
    calc
      cnt f T ≤ (univ.filter (fun v : Vertex n d => i ∈ f v)).card :=
        cnt_le_of_imp f T _ (fun a ha => ha.symm ▸ hi)
      _ = d + 1 := by rw [he, C.2.2 _ (l i).2]
  let m : FacetLabels n → Fin (d + 2) := fun T =>
    if h : T = ∅ then 0 else ⟨cnt f T, by have := hbound T h; omega⟩
  have hm (T : FacetLabels n) (h : T ≠ ∅) : (m T : ℕ) = cnt f T := by simp [m, h]
  refine ⟨m, by simp [m], ?_, ?_⟩
  · intro i
    have hs := sum_cnt_pred f (fun T => i ∈ T)
    have he : (univ.filter (fun v : Vertex n d => i ∈ f v)) = (l i).1 := by
      ext v; simp [f, mem_inc]
    rw [he, C.2.2 _ (l i).2] at hs
    rw [← hs]
    apply Finset.sum_congr rfl
    intro T _
    by_cases h : i ∈ T
    · have ht : T ≠ ∅ := fun hh => by simp [hh] at h
      simp [h, hm T ht]
    · simp [h]
  · intro i j hij
    have hne : (l i).1 ≠ (l j).1 := fun h => hij (l.injective (Subtype.ext h))
    have hv : ∃ v : Vertex n d, ¬ (v ∈ (l i).1 ↔ v ∈ (l j).1) := by
      by_contra hh
      push Not at hh
      exact hne (Finset.ext hh)
    obtain ⟨v, hv⟩ := hv
    have ht : f v ≠ ∅ := by
      intro h
      apply hv
      simp [← mem_inc l, ← show f v = inc l v from rfl, h]
    refine ⟨f v, ?_, ?_⟩
    · rw [hm _ ht]; exact (cnt_pos f _).mpr ⟨v, rfl⟩
    · simpa [f, mem_inc] using hv

theorem prof_val {C : FacetFamily n d} (l : Label C) (T : FacetLabels n)
    (h : T ≠ ∅) : ((prof l).1 T : ℕ) = cnt (inc l) T := by
  simp [prof, h]

theorem enc_iff {C : FacetFamily n d} {m : Profile n d} :
    Encodes C m ↔ ∃ l : Label C, prof l = m := by
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, Subtype.ext (funext fun T => ?_)⟩
    apply Fin.ext
    by_cases h : T = ∅
    · subst T; exact (prof l).2.1.trans m.2.1.symm
    · rw [prof_val l T h]
      exact hl T (Finset.nonempty_iff_ne_empty.mpr h)
  · rintro ⟨l, rfl⟩
    exact ⟨l, fun T ht => (prof_val l T ht.ne_empty).symm⟩

end OMA.Aux_mo_391410

namespace OMA.Aux_mo_391410
open OMA.S_mo_391410
open Finset
variable {n d : ℕ}

theorem mem_congr {A B : Type*} (e : A ≃ B) (s : Finset A) (a : A) :
    e a ∈ e.finsetCongr s ↔ a ∈ s := by
  simp [Equiv.finsetCongr_apply]

theorem nonempty_congr {A B : Type*} (e : A ≃ B) (s : Finset A) :
    (e.finsetCongr s).Nonempty ↔ s.Nonempty := by
  simp [Equiv.finsetCongr_apply]

theorem facets_of_complex {C D : FacetFamily n d} (e : Equiv.Perm (Vertex n d))
    (h : ∀ s, (s ∈ C.toComplex) = (e.finsetCongr s ∈ D.toComplex)) :
    ∀ s, s ∈ C.1 ↔ e.finsetCongr s ∈ D.1 := by
  have aux {C D : FacetFamily n d} (e : Equiv.Perm (Vertex n d))
      (h : ∀ s, s ∈ C.toComplex → e.finsetCongr s ∈ D.toComplex)
      (s : Finset (Vertex n d)) (hs : s ∈ C.1) : e.finsetCongr s ∈ D.1 := by
    have hpos : s.Nonempty := by
      rw [← Finset.card_pos, C.2.2 s hs]
      omega
    obtain ⟨_, t, ht, hst⟩ := h s ⟨hpos, s, hs, Finset.Subset.rfl⟩
    have hcard : t.card = (e.finsetCongr s).card := by
      rw [D.2.2 t ht, Equiv.finsetCongr_apply, Finset.card_map, C.2.2 s hs]
    rwa [Finset.eq_of_subset_of_card_le hst hcard.le]
  intro s
  constructor
  · exact aux e (fun t => (h t).mp) s
  · intro hs
    have hh : ∀ t, t ∈ D.toComplex → e.symm.finsetCongr t ∈ C.toComplex := by
      intro t ht
      apply (h (e.symm.finsetCongr t)).mpr
      simpa only [← Equiv.finsetCongr_symm, Equiv.apply_symm_apply] using ht
    simpa only [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply] using aux e.symm hh _ hs

theorem complex_of_facets {C D : FacetFamily n d} (e : Equiv.Perm (Vertex n d))
    (h : ∀ s, s ∈ C.1 ↔ e.finsetCongr s ∈ D.1) :
    ∀ s, (s ∈ C.toComplex) = (e.finsetCongr s ∈ D.toComplex) := by
  intro s
  apply propext
  change (s.Nonempty ∧ ∃ t ∈ C.1, s ⊆ t) ↔
    ((e.finsetCongr s).Nonempty ∧ ∃ t ∈ D.1, e.finsetCongr s ⊆ t)
  rw [nonempty_congr]
  constructor
  · rintro ⟨hs, t, ht, hst⟩
    exact ⟨hs, e.finsetCongr t, (h t).mp ht, by simpa [Equiv.finsetCongr_apply] using hst⟩
  · rintro ⟨hs, t, ht, hst⟩
    obtain ⟨u, rfl⟩ := e.finsetCongr.surjective t
    exact ⟨hs, u, (h u).mpr ht, by simpa [Equiv.finsetCongr_apply] using hst⟩

theorem prof_perm {C D : FacetFamily n d} (l : Label C) (k : Label D)
    (e : Equiv.Perm (Vertex n d)) (r : Equiv.Perm (Fin n))
    (h : ∀ i, e.finsetCongr (l i).1 = (k (r i)).1) :
    ∀ T, (prof l).1 T = (prof k).1 (r.finsetCongr T) := by
  have hi (v : Vertex n d) : inc k (e v) = r.finsetCongr (inc l v) := by
    ext j
    obtain ⟨i, rfl⟩ := r.surjective j
    rw [mem_inc, mem_congr, mem_inc, ← h, mem_congr]
  intro T
  apply Fin.ext
  by_cases ht : T = ∅
  · subst T
    simpa [Equiv.finsetCongr_apply] using (prof l).2.1.trans (prof k).2.1.symm
  · have hr := (nonempty_congr r T).mpr (Finset.nonempty_iff_ne_empty.mpr ht)
    rw [prof_val _ _ ht, prof_val _ _ hr.ne_empty]
    exact cnt_equiv (inc l) (inc k) e r.finsetCongr hi T

theorem prof_rel_labels {C : FacetFamily n d} (l k : Label C) :
    (profileSetoid n d).r (prof l) (prof k) := by
  refine ⟨l.trans k.symm, prof_perm l k (Equiv.refl _) (l.trans k.symm) ?_⟩
  intro i
  simp

theorem prof_rel_complex {C D : FacetFamily n d} (l : Label C) (k : Label D)
    (h : (complexSetoid n d).r C D) : (profileSetoid n d).r (prof l) (prof k) := by
  obtain ⟨e, he⟩ := h
  let q := e.finsetCongr.subtypeEquiv (facets_of_complex e he)
  let r := (l.trans q).trans k.symm
  refine ⟨r, prof_perm l k e r ?_⟩
  intro i
  simp [r, q]

theorem complex_rel_prof {C D : FacetFamily n d} (l : Label C) (k : Label D)
    (h : (profileSetoid n d).r (prof l) (prof k)) : (complexSetoid n d).r C D := by
  classical
  obtain ⟨r, hr⟩ := h
  let f := r.finsetCongr ∘ inc l
  let g := inc k
  have hn (T : FacetLabels n) (ht : T ≠ ∅) : cnt f T = cnt g T := by
    obtain ⟨U, rfl⟩ := r.finsetCongr.surjective T
    have hu : U ≠ ∅ := fun hh => ht (by simp [hh, Equiv.finsetCongr_apply])
    have hcnt := cnt_equiv (inc l) f (Equiv.refl _) r.finsetCongr (fun a => rfl) U
    have hval : (prof l).1 U = (prof k).1 (r.finsetCongr U) := hr U
    rw [← hcnt, ← prof_val _ _ hu, ← prof_val _ _ ht, hval]
  have hAll : ∀ T, cnt f T = cnt g T := by
    intro T
    by_cases ht : T = ∅
    · subst T
      have hf := sum_cnt f
      have hg := sum_cnt g
      rw [← Finset.sum_erase_add _ _ (mem_univ (∅ : FacetLabels n))] at hf hg
      have he : (∑ T ∈ (univ : Finset (FacetLabels n)).erase ∅, cnt f T) =
          ∑ T ∈ (univ : Finset (FacetLabels n)).erase ∅, cnt g T := by
        apply Finset.sum_congr rfl
        intro T hT
        exact hn T (mem_erase.mp hT).1
      omega
    · exact hn T ht
  let e := permOfCnt f g hAll
  have he (i : Fin n) : e.finsetCongr (l i).1 = (k (r i)).1 := by
    ext v
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [mem_congr, ← mem_inc l, ← mem_inc k]
    change i ∈ inc l a ↔ r i ∈ g (permOfCnt f g hAll a)
    rw [permOfCnt_spec f g hAll]
    exact (mem_congr r (inc l a) i).symm
  refine ⟨e, complex_of_facets e ?_⟩
  intro s
  constructor
  · intro hs
    obtain ⟨i, hi⟩ := l.surjective ⟨s, hs⟩
    have hh : (l i).1 = s := congrArg Subtype.val hi
    rw [← hh, he]
    exact (k (r i)).2
  · intro hs
    obtain ⟨j, hj⟩ := k.surjective ⟨e.finsetCongr s, hs⟩
    obtain ⟨i, rfl⟩ := r.surjective j
    have hh : e.finsetCongr (l i).1 = e.finsetCongr s := (he i).trans (congrArg Subtype.val hj)
    rw [← e.finsetCongr.injective hh]
    exact (l i).2

theorem enc_congr {C : FacetFamily n d} {m : Profile n d} (l : Label C)
    (h : (profileSetoid n d).r (prof l) m) : Encodes C m := by
  obtain ⟨r, hr⟩ := h
  let k : Label C := r.symm.trans l
  apply enc_iff.mpr
  refine ⟨k, Subtype.ext (funext fun T => ?_)⟩
  obtain ⟨U, rfl⟩ := r.finsetCongr.surjective T
  have he := prof_perm l k (Equiv.refl _) r (fun i => by simp [k]) U
  exact he.symm.trans (hr U)

end OMA.Aux_mo_391410

namespace OMA.Aux_mo_391410
open OMA.S_mo_391410
open Finset
variable {n d : ℕ}

theorem total_bound (m : Profile n d) : (∑ T, (m.1 T : ℕ)) ≤ n * (d + 1) := by
  classical
  calc
    (∑ T, (m.1 T : ℕ)) ≤ ∑ T : FacetLabels n, ∑ i : Fin n, if i ∈ T then (m.1 T : ℕ) else 0 := by
      apply Finset.sum_le_sum
      intro T _
      by_cases h : T = ∅
      · subst T; simp [m.2.1]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
        have hh := Finset.single_le_sum (f := fun i : Fin n => if i ∈ T then (m.1 T : ℕ) else 0)
          (s := univ) (fun i _ => Nat.zero_le _) (mem_univ i)
        simpa only [if_pos hi] using hh
    _ = n * (d + 1) := by
      rw [Finset.sum_comm]
      simp [m.2.2.1]

theorem realize (m : Profile n d) : ∃ C : FacetFamily n d, Encodes C m := by
  classical
  let N := n * (d + 1)
  let S := ∑ T, (m.1 T : ℕ)
  let p : FacetLabels n → ℕ := fun T => (m.1 T : ℕ) + if T = ∅ then N - S else 0
  have hp : ∑ T, p T = N := by
    have h := total_bound m
    dsimp [p]
    rw [Finset.sum_add_distrib]
    simp [S]
    omega
  let A := Σ T : FacetLabels n, Fin (p T)
  let e : Vertex n d ≃ A := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, A, Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hp.symm)
  let f : Vertex n d → FacetLabels n := fun v => (e v).1
  have hf (T : FacetLabels n) : cnt f T = p T := by
    let q : {v : Vertex n d // f v = T} ≃ Fin (p T) :=
      (e.subtypeEquiv (q := fun a : A => a.1 = T) (fun _ => Iff.rfl)).trans
        { toFun := fun a => a.2 ▸ a.1.2
          invFun := fun t => ⟨⟨T, t⟩, rfl⟩
          left_inv := by
            rintro ⟨⟨U,u⟩, h⟩
            change U = T at h
            subst U
            rfl
          right_inv := by intro t; rfl }
    have hh := Fintype.card_congr q
    rw [Fintype.card_subtype, Fintype.card_fin] at hh
    exact hh
  have hfn (T : FacetLabels n) (ht : T ≠ ∅) : cnt f T = (m.1 T : ℕ) := by
    rw [hf]; simp [p, ht]
  let s : Fin n → Finset (Vertex n d) := fun i => univ.filter (fun v => i ∈ f v)
  have hs (i : Fin n) : (s i).card = d + 1 := by
    rw [← sum_cnt_pred f (fun T => i ∈ T)]
    refine Eq.trans ?_ (m.2.2.1 i)
    apply Finset.sum_congr rfl
    intro T _
    by_cases hi : i ∈ T
    · have ht : T ≠ ∅ := fun hh => by simp [hh] at hi
      simp [hi, hfn T ht]
    · simp [hi]
  have hInj : Function.Injective s := by
    intro i j hij
    by_contra hne
    obtain ⟨T, hT, hdiff⟩ := m.2.2.2 i j hne
    have ht : T ≠ ∅ := fun hh => by subst T; simp at hdiff
    obtain ⟨v, hv⟩ := (cnt_pos f T).mp (by rwa [hfn T ht])
    apply hdiff
    have hh := Finset.ext_iff.mp hij v
    simpa [s, hv] using hh
  let C : FacetFamily n d := ⟨univ.image s, by
    constructor
    · rw [Finset.card_image_of_injective _ hInj]; simp
    · intro t ht
      obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact hs i⟩
  let l : Label C := Equiv.ofBijective (fun i => ⟨s i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩)
    ⟨fun i j h => hInj (congrArg Subtype.val h), by
      rintro ⟨t, ht⟩
      obtain ⟨i, _, hi⟩ := mem_image.mp ht
      exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨C, l, fun T ht => ?_⟩
  have hi : inc l = f := by
    funext v
    ext i
    rw [mem_inc]
    change v ∈ s i ↔ i ∈ f v
    simp [s]
  change cnt (inc l) T = (m.1 T : ℕ)
  rw [hi, hfn T ht.ne_empty]

noncomputable def quotMap (n d : ℕ) : Quotient (complexSetoid n d) → Quotient (profileSetoid n d) :=
  Quotient.map (fun C => prof (labeling C)) (fun {_ _} h => prof_rel_complex _ _ h)

theorem quotMap_bij (n d : ℕ) : Function.Bijective (quotMap n d) := by
  constructor
  · intro x y
    refine Quotient.inductionOn x (fun C => ?_)
    refine Quotient.inductionOn y (fun D => ?_)
    intro h
    apply Quotient.sound
    exact complex_rel_prof (labeling C) (labeling D) (Quotient.exact h)
  · intro x
    refine Quotient.inductionOn x (fun m => ?_)
    obtain ⟨C, hC⟩ := realize m
    obtain ⟨l, hl⟩ := enc_iff.mp hC
    refine ⟨Quotient.mk _ C, Quotient.sound ?_⟩
    rw [← hl]
    exact prof_rel_labels (labeling C) l

noncomputable def quotEquiv (n d : ℕ) : Quotient (complexSetoid n d) ≃ Quotient (profileSetoid n d) :=
  Equiv.ofBijective (quotMap n d) (quotMap_bij n d)

theorem quotEquiv_spec (C : FacetFamily n d) (m : Profile n d) :
    Encodes C m ↔ quotEquiv n d (Quotient.mk _ C) = Quotient.mk _ m := by
  change Encodes C m ↔ Quotient.mk _ (prof (labeling C)) = Quotient.mk _ m
  constructor
  · intro h
    obtain ⟨l, rfl⟩ := enc_iff.mp h
    exact Quotient.sound (prof_rel_labels _ _)
  · intro h
    exact enc_congr (labeling C) (Quotient.exact h)

end OMA.Aux_mo_391410

namespace OMA.Aux_mo_391410
open OMA.S_mo_391410
open Finset
variable {n d : ℕ}

def actProfile (r : Equiv.Perm (Fin n)) (m : Profile n d) : Profile n d := by
  refine ⟨fun T => m.1 (r.symm.finsetCongr T), ?_, ?_, ?_⟩
  · simpa [Equiv.finsetCongr_apply] using m.2.1
  · intro i
    calc
      (∑ T : FacetLabels n, if i ∈ T then (m.1 (r.symm.finsetCongr T) : ℕ) else 0) =
          ∑ U : FacetLabels n, if r.symm i ∈ U then (m.1 U : ℕ) else 0 := by
        apply Finset.sum_equiv r.symm.finsetCongr (fun _ => by simp)
        intro T _
        simp only [mem_congr]
      _ = d + 1 := m.2.2.1 (r.symm i)
  · intro i j hij
    obtain ⟨T, hT, hdiff⟩ := m.2.2.2 (r.symm i) (r.symm j) (fun h => hij (r.symm.injective h))
    refine ⟨r.finsetCongr T, ?_, ?_⟩
    · simpa only [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply] using hT
    · have hi : i ∈ r.finsetCongr T ↔ r.symm i ∈ T := by
        simpa only [Equiv.apply_symm_apply] using mem_congr r T (r.symm i)
      have hj : j ∈ r.finsetCongr T ↔ r.symm j ∈ T := by
        simpa only [Equiv.apply_symm_apply] using mem_congr r T (r.symm j)
      exact fun h => hdiff (hi.symm.trans (h.trans hj))

local instance : MulAction (Equiv.Perm (Fin n)) (Profile n d) where
  smul := actProfile
  one_smul m := by
    apply Subtype.ext
    funext T
    change m.1 ((1 : Equiv.Perm (Fin n)).symm.finsetCongr T) = m.1 T
    simp [Equiv.Perm.one_def]
  mul_smul r s m := by
    apply Subtype.ext
    funext T
    change m.1 ((r * s).symm.finsetCongr T) = m.1 (s.symm.finsetCongr (r.symm.finsetCongr T))
    rw [Equiv.Perm.mul_def, Equiv.symm_trans, ← Equiv.finsetCongr_trans, Equiv.trans_apply]

theorem orbit_eq_profile (a b : Profile n d) :
    (profileSetoid n d).r a b ↔ (MulAction.orbitRel (Equiv.Perm (Fin n)) (Profile n d)).r a b := by
  rw [show (MulAction.orbitRel (Equiv.Perm (Fin n)) (Profile n d)).r a b ↔
    ∃ r : Equiv.Perm (Fin n), r • b = a from MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.symm, Subtype.ext (funext fun T => ?_)⟩
    change b.1 (r.symm.symm.finsetCongr T) = a.1 T
    exact (hr T).symm
  · rintro ⟨r, hr⟩
    refine ⟨r.symm, ?_⟩
    intro T
    have hh := congrFun (congrArg Subtype.val hr) T
    exact hh.symm

theorem fixed_eq (r : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Profile n d) r) = fixedProfiles n d r := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro m
  rw [MulAction.mem_fixedBy]
  constructor
  · intro hm T
    have hh := congrFun (congrArg Subtype.val hm) (r.finsetCongr T)
    change m.1 (r.symm.finsetCongr (r.finsetCongr T)) = m.1 (r.finsetCongr T) at hh
    simpa only [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply] using hh
  · intro hm
    apply Subtype.ext
    funext T
    change m.1 (r.symm.finsetCongr T) = m.1 T
    simpa only [← Equiv.finsetCongr_symm, Equiv.apply_symm_apply] using hm (r.symm.finsetCongr T)

theorem burnside (n d : ℕ) :
    Nat.card (Quotient (complexSetoid n d)) =
      (∑ σ : Equiv.Perm (Fin n), fixedProfiles n d σ) / n.factorial := by
  classical
  let : Finite (Profile n d) := Finite.of_injective (fun m => m.1) Subtype.val_injective
  let (r : Equiv.Perm (Fin n)) : Fintype (MulAction.fixedBy (Profile n d) r) :=
    Fintype.ofFinite _
  let : Fintype (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Profile n d))) :=
    Fintype.ofFinite _
  have hh := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (Profile n d)
  rw [Fintype.card_perm, Fintype.card_fin] at hh
  simp only [Fintype.card_eq_nat_card, fixed_eq] at hh
  rw [hh, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
  exact Nat.card_congr ((quotEquiv n d).trans (Quotient.congrRight orbit_eq_profile))

end OMA.Aux_mo_391410

theorem OMA.solution : type_of% @OMA.S_mo_391410.main := by
  open OMA.S_mo_391410 OMA.Aux_mo_391410 in
  refine ⟨fun n d => ⟨⟨quotEquiv n d, fun C m => quotEquiv_spec C m⟩, burnside n d⟩, ?_⟩
  refine ⟨{0,1}, {1,2}, {0,1}, ?_⟩
  decide
