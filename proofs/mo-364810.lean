import OMAStatements.S_mo_364810

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace OMA.M364810
open OMA.S_mo_364810 (U)

def want (a : Fin 8) (i : Fin 3) : Bool := a.val.testBit i.val

def first (p : Fin 3 → Bool) : Fin 3 := if p 0 then 0 else if p 1 then 1 else 2

def double (a : Fin 8) : Bool := a == 3 || a == 5 || a == 6

def dropIdx (a b : Fin 8) : Fin 3 :=
  let common := fun i => want a i && want b i
  let c := first common
  let i := first (want a)
  let j := first (want b)
  if common c then c
  else if a = 0 then j
  else if b = 0 then i
  else if double a then j + 1
  else if double b then i + 1
  else if i = j + 1 then i else j

def keep (a b : Fin 8) (i : Fin 3) : Bool := !(i == dropIdx a b) && !(a == 6 && b == 7 && i == 2)

def qty (a b c : Fin 8) : ℕ := ∑ i : Fin 3, if keep a b i && !want c i then 1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma truthful₁ : ∀ a b x : Fin 8, qty x b a ≤ qty a b a := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma truthful₂ : ∀ a b x : Fin 8, qty a x b ≤ qty a b b := by decide

lemma hit₁ : ∀ a b : Fin 8, (∃ i : Fin 3, want a i = false) →
    ∃ i : Fin 3, keep a b i = true ∧ want a i = false := by decide

lemma hit₂ : ∀ a b : Fin 8, (∃ i : Fin 3, want b i = false) →
    ∃ i : Fin 3, keep a b i = true ∧ want b i = false := by decide

lemma drop_spec (a b : Fin 8) : keep a b (dropIdx a b) = false := by simp [keep]

lemma keep_nonempty : ∀ a b : Fin 8, ∃ i : Fin 3, keep a b i = true := by decide

def pack (p q r : Bool) : Fin 8 := ⟨(if p then 1 else 0) + (if q then 2 else 0) + (if r then 4 else 0), by cases p <;> cases q <;> cases r <;> decide⟩

lemma pack_spec (p : Fin 3 → Bool) (i : Fin 3) : want (pack (p 0) (p 1) (p 2)) i = p i := by
  have h : ∀ p q r : Bool, want (pack p q r) 0 = p ∧ want (pack p q r) 1 = q ∧ want (pack p q r) 2 = r := by decide
  have h' := h (p 0) (p 1) (p 2)
  fin_cases i
  · exact h'.1
  · exact h'.2.1
  · exact h'.2.2

noncomputable abbrev d : ℝ := 1 / 3
noncomputable def sh (i : Fin 3) : ℝ := (i.val : ℝ) / 3

lemma sh0 : sh 0 = 0 := by norm_num [sh]
lemma sh1 : sh 1 = d := by norm_num [sh, d]
lemma sh2 : sh 2 = 2*d := by norm_num [sh, d]

lemma sh_bd (i : Fin 3) : 0 ≤ sh i ∧ sh i + d ≤ 1 := by
  fin_cases i
  · change 0 ≤ sh 0 ∧ sh 0 + d ≤ 1
    norm_num [sh0, d]
  · change 0 ≤ sh 1 ∧ sh 1 + d ≤ 1
    norm_num [sh1, d]
  · change 0 ≤ sh 2 ∧ sh 2 + d ≤ 1
    norm_num [sh2, d]

def code (S : Set ℝ) (t : ℝ) (a : Fin 8) : Prop := ∀ i, want a i = false ↔ t + sh i ∈ S

lemma code_exists (S : Set ℝ) (t : ℝ) : ∃ a, code S t a := by
  classical
  let p : Fin 3 → Bool := fun i => decide (t + sh i ∉ S)
  refine ⟨pack (p 0) (p 1) (p 2), ?_⟩
  intro i
  rw [pack_spec]
  simp [p]

lemma code_unique {S : Set ℝ} {t : ℝ} {a b : Fin 8} (ha : code S t a) (hb : code S t b) : a = b := by
  have h : ∀ a b : Fin 8, want a 0 = want b 0 → want a 1 = want b 1 → want a 2 = want b 2 → a = b := by decide
  have eq (i : Fin 3) : want a i = want b i := by
    have hi := (ha i).trans (hb i).symm
    revert hi
    cases want a i <;> cases want b i <;> simp
  exact h a b (eq 0) (eq 1) (eq 2)

def tile (i : Fin 3) : Set ℝ := Ioo (sh i) (sh i + d)

lemma tile_disj : Pairwise (Function.onFun Disjoint tile) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x h hx
  change sh i < x ∧ x < sh i + d at h
  change sh j < x ∧ x < sh j + d at hx
  fin_cases i <;> fin_cases j <;> simp_all [sh0, sh1, sh2, d] <;> linarith

lemma cover_unit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (∃ i, x ∈ tile i) ∨ x ∈ ({0, d, 2*d, 1} : Set ℝ) := by
  obtain ⟨h0,h1⟩ := hx
  by_cases h : x = 0 ∨ x = d ∨ x = 2*d ∨ x = 1
  · right; simpa using h
  push Not at h
  left
  by_cases c : x < d
  · exact ⟨0, by simp only [tile, mem_Ioo, sh0, zero_add]; exact ⟨lt_of_le_of_ne h0 (Ne.symm h.1), c⟩⟩
  by_cases e : x < 2*d
  · exact ⟨1, by simp only [tile, mem_Ioo, sh1]; constructor <;> linarith [lt_of_le_of_ne (le_of_not_gt c) (Ne.symm h.2.1)]⟩
  have eq : 2*d+d = (1:ℝ) := by norm_num [d]
  exact ⟨2, by rw [tile, sh2, eq]; exact ⟨lt_of_le_of_ne (le_of_not_gt e) (Ne.symm h.2.2.1), lt_of_le_of_ne h1 h.2.2.2⟩⟩

lemma ae_off {F : Set ℝ} (hf : F.Finite) : ∀ᵐ x : ℝ ∂volume, x ∉ F := by
  apply ae_iff.mpr
  simpa only [not_not, ofPred_mem_eq] using hf.measure_zero (volume : Measure ℝ)

noncomputable def ind (S : Set ℝ) (i : Fin 3) : ℝ → ℝ≥0∞ :=
  (Ioo 0 d ∩ (fun t : ℝ => t + sh i) ⁻¹' S).indicator 1

lemma ind_meas {S : Set ℝ} (hS : MeasurableSet S) (i : Fin 3) : Measurable (ind S i) :=
  measurable_const.indicator (measurableSet_Ioo.inter (hS.preimage (measurable_id.add_const _)))

lemma sumMeasure {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1) :
    volume S = ∫⁻ t, ∑ i : Fin 3, ind S i t := by
  rw [lintegral_finsetSum _ (fun i _ => ind_meas hS i)]
  have e (i : Fin 3) : ∫⁻ t, ind S i t = volume (S ∩ tile i) := by
    calc
      _ = volume (Ioo 0 d ∩ (fun t : ℝ => t + sh i) ⁻¹' S) :=
        lintegral_indicator_one (measurableSet_Ioo.inter (hS.preimage (measurable_id.add_const _)))
      _ = _ := by
        have hp : Ioo 0 d ∩ (fun t : ℝ => t + sh i) ⁻¹' S = (fun t : ℝ => t + sh i) ⁻¹' (S ∩ tile i) := by
          ext t
          simp only [mem_inter_iff, mem_preimage, tile, mem_Ioo]
          constructor <;> intro h
          · exact ⟨h.2, by constructor <;> linarith [h.1.1,h.1.2]⟩
          · exact ⟨by constructor <;> linarith [h.2.1,h.2.2], h.1⟩
        rw [hp]
        exact (measurePreserving_add_right volume (sh i)).measure_preimage (hS.inter measurableSet_Ioo).nullMeasurableSet
  simp_rw [e]
  calc
    volume S = volume (⋃ i : Fin 3, S ∩ tile i) := by
      apply measure_congr
      have hf : ({0, d, 2*d, 1} : Set ℝ).Finite := by simp
      filter_upwards [ae_off hf] with x hx
      apply propext
      change x ∈ S ↔ x ∈ ⋃ i : Fin 3, S ∩ tile i
      simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ((cover_unit (hsub h)).resolve_right hx).imp fun i hi => ⟨h,hi⟩, fun ⟨_,h,_⟩ => h⟩
    _ = ∑' i : Fin 3, volume (S ∩ tile i) :=
      measure_iUnion (fun _ _ h => (tile_disj h).mono inter_subset_right inter_subset_right) (fun _ => hS.inter measurableSet_Ioo)
    _ = _ := tsum_fintype _

lemma ae_witness {p : ℝ → Prop} (hp : ∀ᵐ x ∂volume, p x) {s : Set ℝ} (hs : volume s ≠ 0) : ∃ x ∈ s, p x := by
  by_contra! h
  exact hs (measure_mono_null h (ae_iff.mp hp))

lemma Ioo_vol {a b : ℝ} (h : a < b) : volume (Ioo a b) ≠ 0 := by
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr h)

lemma finite_union_U {ι : Type} [Fintype ι] (l r : ι → ℝ)
    (h : ∀ i, 0 ≤ l i ∧ l i < r i ∧ r i ≤ 1)
    (hne : (⋃ i, Icc (l i) (r i)).Nonempty) : ∃ C : U, C.val = ⋃ i, Icc (l i) (r i) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨_, hne, iUnion_subset (fun i => Icc_subset_Icc (h i).1 (h i).2.2),
    Fintype.card ι, l ∘ e, r ∘ e, fun i => (h (e i)).2.1, ?_⟩, rfl⟩
  ext x
  simp only [mem_iUnion, Function.comp_apply]
  exact e.surjective.exists (p := fun i => x ∈ Icc (l i) (r i))

lemma bracket {F : Set ℝ} (hF : F.Finite) {t a b : ℝ} (ha : a ∈ F) (hb : b ∈ F)
    (hat : a < t) (htb : t < b) (ht : t ∉ F) :
    ∃ l ∈ F, ∃ r ∈ F, a ≤ l ∧ r ≤ b ∧ l < t ∧ t < r ∧ Disjoint (Ioo l r) F := by
  rcases exists_max_image (F ∩ Iio t) id (hF.subset inter_subset_left) ⟨a, ha, hat⟩ with ⟨l, hl, hmax⟩
  rcases exists_min_image (F ∩ Ioi t) id (hF.subset inter_subset_left) ⟨b, hb, htb⟩ with ⟨r, hr, hmin⟩
  refine ⟨l, hl.1, r, hr.1, hmax a ⟨ha,hat⟩, hmin b ⟨hb,htb⟩, hl.2, hr.2, ?_⟩
  refine disjoint_left.mpr fun x hx hxF => ?_
  rcases lt_trichotomy x t with hlt | he | hgt
  · exact (not_lt_of_ge (hmax x ⟨hxF, hlt⟩)) hx.1
  · exact ht (he ▸ hxF)
  · exact (not_lt_of_ge (hmin x ⟨hxF, hgt⟩)) hx.2

lemma mem_const {F : Set ℝ} {l r t u a b c : ℝ}
    (hd : Disjoint (Ioo l r) F) (ht : t ∈ Ioo l r) (hu : u ∈ Ioo l r)
    (ha : a - c ∈ F) (hb : b - c ∈ F) : t+c ∈ Icc a b ↔ u+c ∈ Icc a b := by
  have hna := fun h => disjoint_left.mp hd h ha
  have hnb := fun h => disjoint_left.mp hd h hb
  obtain ⟨htl,htr⟩ := ht
  obtain ⟨hul,hur⟩ := hu
  simp only [mem_Icc]
  constructor <;> intro h <;> constructor
  · by_contra! H; exact hna ⟨by linarith [h.1], by linarith [h.1]⟩
  · by_contra! H; exact hnb ⟨by linarith [h.2], by linarith [h.2]⟩
  · by_contra! H; exact hna ⟨by linarith [h.1], by linarith [h.1]⟩
  · by_contra! H; exact hnb ⟨by linarith [h.2], by linarith [h.2]⟩

lemma breakpoints (A : U) : ∃ F : Set ℝ, F.Finite ∧
    ∀ {l r t u : ℝ}, Disjoint (Ioo l r) F → t ∈ Ioo l r → u ∈ Ioo l r →
    ∀ i, t + sh i ∈ A.val ↔ u + sh i ∈ A.val := by
  rcases A.property.2.2 with ⟨n, a, b, _, eq⟩
  let F : Set ℝ := (range fun p : Fin n × Fin 3 => a p.1 - sh p.2) ∪
    (range fun p : Fin n × Fin 3 => b p.1 - sh p.2)
  refine ⟨F, (finite_range _).union (finite_range _), ?_⟩
  intro l r t u hd ht hu i
  rw [eq]
  simp only [mem_iUnion]
  exact exists_congr fun j => mem_const hd ht hu (Or.inl ⟨(j,i), rfl⟩) (Or.inr ⟨(j,i), rfl⟩)

def realises (A B C : U) : Prop :=
  ∀ᵐ t : ℝ ∂volume, t ∈ Ioo 0 d → ∀ a b, code A.val t a → code B.val t b →
    ∀ i, t + sh i ∈ C.val ↔ keep a b i = true

lemma tile_index {t l r : ℝ} {i j : Fin 3} (ht : t ∈ Ioo 0 d) (hl : 0 ≤ l) (hr : r ≤ d)
    (hp : l + sh j ≤ t + sh i ∧ t + sh i ≤ r + sh j) : i = j := by
  have ht0 := ht.1
  have ht1 : t < 1 / 3 := ht.2
  change r ≤ 1 / 3 at hr
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [sh] at hp; exfalso; linarith [hp.1,hp.2])

lemma realise_exists (A B : U) : ∃ C : U, realises A B C := by
  classical
  rcases breakpoints A with ⟨FA, hFA, hA⟩
  rcases breakpoints B with ⟨FB, hFB, hB⟩
  let F : Set ℝ := {0,d} ∪ (FA ∪ FB)
  have hF : F.Finite := (by simp : ({0,d} : Set ℝ).Finite).union (hFA.union hFB)
  have hdA {l r : ℝ} (h : Disjoint (Ioo l r) F) : Disjoint (Ioo l r) FA :=
    h.mono_right fun _ hx => Or.inr (Or.inl hx)
  have hdB {l r : ℝ} (h : Disjoint (Ioo l r) F) : Disjoint (Ioo l r) FB :=
    h.mono_right fun _ hx => Or.inr (Or.inr hx)
  let good (p : F × F × Fin 3) : Prop :=
    0 ≤ p.1.val ∧ p.1.val < p.2.1.val ∧ p.2.1.val ≤ d ∧ Disjoint (Ioo p.1.val p.2.1.val) F ∧
    ∃ u ∈ Ioo p.1.val p.2.1.val, ∃ a b, code A.val u a ∧ code B.val u b ∧ keep a b p.2.2 = true
  let I := {p : F × F × Fin 3 // good p}
  let l (p : I) : ℝ := p.val.1.val + sh p.val.2.2
  let r (p : I) : ℝ := p.val.2.1.val + sh p.val.2.2
  letI : Fintype F := hF.fintype
  letI : Fintype I := Fintype.ofFinite I
  have hlr (p : I) : 0 ≤ l p ∧ l p < r p ∧ r p ≤ 1 := by
    have h := p.property
    change 0 ≤ p.val.1.val ∧ p.val.1.val < p.val.2.1.val ∧ p.val.2.1.val ≤ d ∧ _ at h
    have hs := sh_bd p.val.2.2
    dsimp [l,r]
    exact ⟨by linarith [h.1,hs.1], by linarith [h.2.1], by linarith [h.2.2.1,hs.2]⟩
  have eF := ae_off hF
  have forward {t : ℝ} (ht : t ∈ Ioo 0 d) (htF : t ∉ F) {a b : Fin 8}
      (ha : code A.val t a) (hb : code B.val t b) (i : Fin 3) (hi : keep a b i = true) :
      t + sh i ∈ ⋃ p : I, Icc (l p) (r p) := by
    rcases bracket hF (show 0 ∈ F from Or.inl (by simp)) (show d ∈ F from Or.inl (by simp)) ht.1 ht.2 htF with
      ⟨L, hL, R, hR, h0, h1, hLt, htR, hd⟩
    let p : I := ⟨(⟨L,hL⟩,⟨R,hR⟩,i), h0, hLt.trans htR, h1, hd, t, ⟨hLt,htR⟩, a, b, ha, hb, hi⟩
    exact mem_iUnion.mpr ⟨p, add_le_add_left hLt.le _, add_le_add_left htR.le _⟩
  have hne : (⋃ p : I, Icc (l p) (r p)).Nonempty := by
    obtain ⟨t, ht, hf⟩ := ae_witness eF (Ioo_vol (show 0 < d by norm_num [d]))
    obtain ⟨a, ha⟩ := code_exists A.val t
    obtain ⟨b, hb⟩ := code_exists B.val t
    obtain ⟨i, hi⟩ := keep_nonempty a b
    exact ⟨_, forward ht hf ha hb i hi⟩
  obtain ⟨C,hC⟩ := finite_union_U l r hlr hne
  refine ⟨C, ?_⟩
  filter_upwards [eF] with t htF
  intro ht a b ha hb i
  rw [hC]
  refine ⟨?_, forward ht htF ha hb i⟩
  intro hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp hx
  have hbounds := p.property
  change 0 ≤ p.val.1.val ∧ p.val.1.val < p.val.2.1.val ∧ p.val.2.1.val ≤ d ∧ _ at hbounds
  have hij := tile_index ht hbounds.1 hbounds.2.2.1 hp
  subst i
  change p.val.1.val + sh p.val.2.2 ≤ t + sh p.val.2.2 ∧ t + sh p.val.2.2 ≤ p.val.2.1.val + sh p.val.2.2 at hp
  have htseg : t ∈ Ioo p.val.1.val p.val.2.1.val :=
    ⟨lt_of_le_of_ne (by linarith [hp.1]) (fun he => htF (he.symm ▸ p.val.1.property)),
     lt_of_le_of_ne (by linarith [hp.2]) (fun he => htF (he ▸ p.val.2.1.property))⟩
  rcases hbounds.2.2.2 with ⟨hd,u,hu,a',b',ha',hb',hk⟩
  have hat : code A.val t a' := fun k => (ha' k).trans (hA (hdA hd) hu htseg k)
  have hbt : code B.val t b' := fun k => (hb' k).trans (hB (hdB hd) hu htseg k)
  rwa [code_unique hat ha, code_unique hbt hb] at hk

noncomputable def mech (p : U × U) : U := (realise_exists p.1 p.2).choose

lemma spec (A B : U) : realises A B (mech (A,B)) := (realise_exists A B).choose_spec

lemma Umeas (A : U) : MeasurableSet A.val := by
  rcases A.property.2.2 with ⟨n,a,b,_,eq⟩
  rw [eq]
  exact MeasurableSet.iUnion fun _ => measurableSet_Icc

lemma Usub (A : U) : A.val ⊆ Icc 0 1 := A.property.2.1

lemma Uvol (A : U) : volume A.val ≠ 0 := by
  rcases A.property with ⟨hne,_,n,a,b,h,eq⟩
  obtain ⟨x,hx⟩ := hne
  rw [eq] at hx
  obtain ⟨i,_⟩ := mem_iUnion.mp hx
  have hsub : Ioo (a i) (b i) ⊆ A.val := by
    rw [eq]
    exact Ioo_subset_Icc_self.trans (subset_iUnion (fun j => Icc (a j) (b j)) i)
  exact ne_of_gt ((pos_iff_ne_zero.mpr (Ioo_vol (h i))).trans_le (measure_mono hsub))

lemma tally {S R : Set ℝ} {a b c : Fin 8} {t : ℝ} (ht : t ∈ Ioo 0 d) (hc : code R t c)
    (hk : ∀ i, t + sh i ∈ S ↔ keep a b i = true) :
    (∑ i : Fin 3, ind (S ∩ R) i t) = (qty a b c : ℝ≥0∞) := by
  rw [qty, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hs := hk i
  have hr := (hc i).symm
  simp only [ind, Set.indicator, mem_inter_iff, mem_preimage, ht, true_and, hs, hr]
  cases keep a b i <;> cases want c i <;> simp

lemma outside {t : ℝ} (ht : t ∉ Ioo 0 d) (S : Set ℝ) : (∑ i : Fin 3, ind S i t) = 0 := by
  simp only [ind, Set.indicator, mem_inter_iff, ht, false_and, if_false, Finset.sum_const_zero]

lemma score (A R : U) : volume (A.val ∩ R.val) = ∫⁻ t, ∑ i : Fin 3, ind (A.val ∩ R.val) i t :=
  sumMeasure ((Umeas A).inter (Umeas R)) (inter_subset_left.trans (Usub A))

lemma incentive₁ (A B X : U) : volume ((mech (X,B)).val ∩ A.val) ≤ volume ((mech (A,B)).val ∩ A.val) := by
  rw [score, score]
  apply lintegral_mono_ae
  filter_upwards [spec X B, spec A B] with t hx hab
  by_cases ht : t ∈ Ioo 0 d
  · obtain ⟨a,ha⟩ := code_exists A.val t
    obtain ⟨b,hb⟩ := code_exists B.val t
    obtain ⟨x,hx'⟩ := code_exists X.val t
    rw [tally ht ha (hx ht x b hx' hb), tally ht ha (hab ht a b ha hb)]
    exact_mod_cast truthful₁ a b x
  · simp only [outside ht, le_refl]

lemma incentive₂ (A B X : U) : volume ((mech (A,X)).val ∩ B.val) ≤ volume ((mech (A,B)).val ∩ B.val) := by
  rw [score, score]
  apply lintegral_mono_ae
  filter_upwards [spec A X, spec A B] with t hx hab
  by_cases ht : t ∈ Ioo 0 d
  · obtain ⟨a,ha⟩ := code_exists A.val t
    obtain ⟨b,hb⟩ := code_exists B.val t
    obtain ⟨x,hx'⟩ := code_exists X.val t
    rw [tally ht hb (hx ht a x ha hx'), tally ht hb (hab ht a b ha hb)]
    exact_mod_cast truthful₂ a b x
  · simp only [outside ht, le_refl]

lemma slice_witness (A : U) {p : ℝ → Prop} (hp : ∀ᵐ t ∂volume, p t) :
    ∃ t, p t ∧ t ∈ Ioo 0 d ∧ ∃ i, t + sh i ∈ A.val := by
  by_contra! hn
  have hz : (fun t => ∑ i : Fin 3, ind A.val i t) =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [hp] with t ht
    have hi (i : Fin 3) : ¬ (t ∈ Ioo 0 d ∧ t + sh i ∈ A.val) :=
      fun h => hn t ht h.1 i h.2
    simp only [ind, Set.indicator, mem_inter_iff, mem_preimage, hi, if_false, Finset.sum_const_zero]
  exact Uvol A (by rw [sumMeasure (Umeas A) (Usub A), lintegral_congr_ae hz, lintegral_zero])

lemma mech_hit (A B : U) : ((mech (A,B)).val ∩ A.val).Nonempty ∧ ((mech (A,B)).val ∩ B.val).Nonempty := by
  constructor
  · obtain ⟨t, hs, ht, j, hj⟩ := slice_witness A (spec A B)
    obtain ⟨a,ha⟩ := code_exists A.val t
    obtain ⟨b,hb⟩ := code_exists B.val t
    obtain ⟨i,hi,hii⟩ := hit₁ a b ⟨j, (ha j).mpr hj⟩
    exact ⟨_, (hs ht a b ha hb i).mpr hi, (ha i).mp hii⟩
  · obtain ⟨t, hs, ht, j, hj⟩ := slice_witness B (spec A B)
    obtain ⟨a,ha⟩ := code_exists A.val t
    obtain ⟨b,hb⟩ := code_exists B.val t
    obtain ⟨i,hi,hii⟩ := hit₂ a b ⟨j, (hb j).mpr hj⟩
    exact ⟨_, (hs ht a b ha hb i).mpr hi, (hb i).mp hii⟩

lemma mech_proper (A B : U) : (mech (A,B)).val ≠ Icc 0 1 := by
  intro h
  obtain ⟨t, ht, hs⟩ := ae_witness (spec A B) (Ioo_vol (show 0 < d by norm_num [d]))
  obtain ⟨a,ha⟩ := code_exists A.val t
  obtain ⟨b,hb⟩ := code_exists B.val t
  let i := dropIdx a b
  have bds := sh_bd i
  have hx : t + sh i ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1,bds.1], by linarith [ht.2,bds.2]⟩
  have hk := (hs ht a b ha hb i).mp (h.symm ▸ hx)
  simp [i, drop_spec] at hk

lemma interval_U {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ A : U, A.val = Icc a b := by
  refine ⟨⟨Icc a b, ⟨a, le_rfl, hab.le⟩, Icc_subset_Icc ha hb,
    1, fun _ => a, fun _ => b, fun _ => hab, ?_⟩, rfl⟩
  ext x
  simp only [mem_iUnion]
  exact ⟨fun h => ⟨0,h⟩, fun ⟨_,h⟩ => h⟩

lemma A_code {A : U} {t : ℝ} (hA : A.val = Icc 0 d) (ht : t ∈ Ioo 0 (d/2)) : code A.val t 6 := by
  intro i
  have h : ∀ i : Fin 3, want 6 i = false ↔ i = 0 := by decide
  rw [h, hA]
  have ht0 := ht.1
  have ht1 := ht.2
  fin_cases i <;> norm_num [sh, d, mem_Icc] at * <;> (try constructor) <;> (try intro hh) <;> linarith

lemma B_code {B : U} {t : ℝ} (hB : B.val = Icc (d/2) d) (ht : t ∈ Ioo 0 (d/2)) : code B.val t 7 := by
  intro i
  have h : ∀ i : Fin 3, want 7 i = true := by decide
  rw [h i, hB]
  have ht0 := ht.1
  have ht1 := ht.2
  fin_cases i <;> norm_num [sh, d, mem_Icc] at * <;> intro h₁ <;> linarith

lemma C_code {C : U} {t : ℝ} (hC : ∀ i, t + sh i ∈ C.val ↔ keep 6 7 i = true) : code C.val t 6 := by
  have h : ∀ i : Fin 3, want 6 i = false ↔ keep 6 7 i = true := by decide
  exact fun i => (h i).trans (hC i).symm

lemma not_fixed : ∃ A B : U, mech (mech (A,B), mech (A,B)) ≠ mech (A,B) := by
  obtain ⟨A,hA⟩ := interval_U (a := 0) (b := d) (by norm_num) (by norm_num [d]) (by norm_num [d])
  obtain ⟨B,hB⟩ := interval_U (a := d/2) (b := d) (by norm_num [d]) (by norm_num [d]) (by norm_num [d])
  let C := mech (A,B)
  refine ⟨A,B,?_⟩
  change mech (C,C) ≠ C
  obtain ⟨t,ht,hC,hD⟩ := ae_witness ((spec A B).and (spec C C)) (Ioo_vol (show 0 < d/2 by norm_num [d]))
  have ht' : t ∈ Ioo 0 d := ⟨ht.1, ht.2.trans (by norm_num [d])⟩
  have hC' : ∀ i, t + sh i ∈ C.val ↔ keep 6 7 i = true := hC ht' 6 7 (A_code hA ht) (B_code hB ht)
  have hc := C_code hC'
  have hin : t + sh 2 ∈ (mech (C,C)).val := (hD ht' 6 6 hc hc 2).mpr (by decide)
  intro he
  have hfalse : keep 6 7 2 = true := (hC' 2).mp (he ▸ hin)
  exact (by decide : keep 6 7 2 ≠ true) hfalse

end OMA.M364810

open OMA.M364810

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364810.main) := by
  intro h
  have eq := h mech (fun A B =>
    ⟨mech_proper A B, (mech_hit A B).1, (mech_hit A B).2, incentive₁ A B, incentive₂ A B⟩)
  obtain ⟨A,B,hn⟩ := not_fixed
  apply hn
  have hm : mech (A,B) ∈ Set.range mech := ⟨(A,B), rfl⟩
  rw [eq] at hm
  exact hm
