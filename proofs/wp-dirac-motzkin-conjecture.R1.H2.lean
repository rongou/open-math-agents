import OMAReductions.R_wp_dirac_motzkin_conjecture_R1

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- The Sylvester–Gallai lemma below is from Formal Conjectures,
-- FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean.

namespace SylvesterGallai

open RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def areaSq (u v : V) : ℝ :=
  ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2

private lemma areaSq_nonneg (u v : V) : 0 ≤ areaSq u v := by
  have h := abs_real_inner_le_norm u v
  have := pow_le_pow_left₀ (abs_nonneg ⟪u, v⟫) h 2
  dsimp [areaSq]
  nlinarith [sq_abs ⟪u, v⟫]

private lemma areaSq_comm (u v : V) : areaSq u v = areaSq v u := by
  simp only [areaSq, real_inner_comm v u]
  ring

private lemma areaSq_smul (u v : V) (t : ℝ) :
    areaSq (t • u) v = t ^ 2 * areaSq u v := by
  simp [areaSq, norm_smul, real_inner_smul_left, mul_pow]
  ring

private lemma areaSq_shear (u v : V) (t : ℝ) : areaSq u (v + t • u) = areaSq u v := by
  simp only [areaSq, norm_add_sq_real, inner_add_right, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_self_eq_norm_sq,
    real_inner_comm v u]
  ring

private lemma areaSq_zero_iff {u v : V} (hu : u ≠ 0) :
    areaSq u v = 0 ↔ ∃ t : ℝ, v = t • u := by
  have hn : 0 < ‖u‖ ^ 2 := by positivity
  constructor
  · intro h
    refine ⟨⟪u, v⟫ / ‖u‖ ^ 2, ?_⟩
    have hz : ‖v - (⟪u, v⟫ / ‖u‖ ^ 2) • u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real]
      simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm v u]
      dsimp [areaSq] at h
      field_simp
      rw [← real_inner_comm u v] at h
      nlinarith
    have : v - (⟪u, v⟫ / ‖u‖ ^ 2) • u = 0 := by
      exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp hz)
    exact sub_eq_zero.mp this
  · rintro ⟨t, rfl⟩
    simp [areaSq, norm_smul, real_inner_smul_right, mul_pow]
    ring

private lemma mem_line {a b x : V} :
    x ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, x = a + t • (b - a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by simpa [add_comm] using ht.symm⟩

private noncomputable def heightSq (p a b : V) : ℝ :=
  areaSq (b - a) (p - a) / ‖b - a‖ ^ 2

private lemma areaSq_pos {p a b : V} (hab : a ≠ b) (hp : p ∉ line[ℝ, a, b]) :
    0 < areaSq (b - a) (p - a) := by
  refine lt_of_le_of_ne (areaSq_nonneg _ _) ?_
  intro h
  obtain ⟨t, ht⟩ := (areaSq_zero_iff (sub_ne_zero.mpr hab.symm)).mp h.symm
  apply hp
  exact mem_line.mpr ⟨t, by rw [← ht]; abel⟩

private lemma off_line {a b p x y : V} (hp : p ∉ line[ℝ, a, b])
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b]) (hxy : x ≠ y) :
    x ∉ line[ℝ, p, y] := by
  intro h
  have hc := collinear_insert_of_mem_affineSpan_pair h
  have hp' : p ∈ line[ℝ, x, y] :=
    hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
  exact hp ((affineSpan_pair_le_of_mem_of_mem hx hy) hp')

private lemma areaSq_triangle (p x y : V) :
    areaSq (y - p) (x - p) = areaSq (x - y) (p - y) := by
  have h₁ : x - p = (x - y) + (y - p) := by abel
  have h₂ : p - y = -(y - p) := by abel
  rw [h₁]
  have he := areaSq_shear (y - p) (x - y) 1
  simp only [one_smul] at he
  rw [he, areaSq_comm, h₂]
  simp only [areaSq, norm_neg, inner_neg_right, neg_sq]

/-- Kelly's strict inequality for two points on the same side of the perpendicular foot. -/
private lemma heightSq_lt {a b p x y : V} (hab : a ≠ b) (hp : p ∉ line[ℝ, a, b])
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b])
    (hs : 0 ≤ ⟪x - p, b - a⟫ * ⟪y - p, b - a⟫)
    (ho : ⟪x - p, b - a⟫ ^ 2 ≤ ⟪y - p, b - a⟫ ^ 2) :
    heightSq x p y < heightSq p a b := by
  obtain ⟨s, hx'⟩ := mem_line.mp hx
  obtain ⟨t, hy'⟩ := mem_line.mp hy
  let v := b - a
  let A := areaSq v (p - a)
  let X := ⟪x - p, v⟫
  let Y := ⟪y - p, v⟫
  have hv : 0 < ‖v‖ ^ 2 := by
    have : v ≠ 0 := sub_ne_zero.mpr hab.symm
    positivity
  have hA : 0 < A := areaSq_pos hab hp
  have hy₀ : y - p ≠ 0 := sub_ne_zero.mpr (fun h => hp (h ▸ hy))
  have hypos : 0 < ‖y - p‖ ^ 2 := by positivity
  have hd : Y - X = (t - s) * ‖v‖ ^ 2 := by
    dsimp [X, Y]
    rw [← inner_sub_left]
    have : y - p - (x - p) = (t - s) • v := by rw [hx', hy']; module
    rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have ha : areaSq (y - p) (x - p) = (s - t) ^ 2 * A := by
    rw [areaSq_triangle]
    have h₁ : x - y = (s - t) • v := by rw [hx', hy']; module
    have h₂ : p - y = (p - a) + (-t) • v := by rw [hy']; module
    rw [h₁, h₂, areaSq_smul, areaSq_shear]
  have hn : ‖y - p‖ ^ 2 * ‖v‖ ^ 2 = A + Y ^ 2 := by
    have h : areaSq v (y - p) = A := by
      have : y - p = -(p - a) + t • v := by rw [hy']; module
      rw [this, areaSq_shear]
      change areaSq v (-(p - a)) = areaSq v (p - a)
      simp only [areaSq, norm_neg, inner_neg_right, neg_sq]
    dsimp [areaSq, A, Y] at h ⊢
    rw [← real_inner_comm v (y - p)] at h
    linarith
  have hXY : X ^ 2 ≤ X * Y := by
    nlinarith [sq_nonneg (X * Y - X ^ 2)]
  have hstrict : (Y - X) ^ 2 < A + Y ^ 2 := by nlinarith
  rw [heightSq, heightSq, div_lt_div_iff₀ hypos hv]
  have heq : areaSq (y - p) (x - p) * ‖v‖ ^ 2 * ‖v‖ ^ 2 = A * (Y - X) ^ 2 := by
    rw [ha, hd]
    ring
  have hmul := mul_lt_mul_of_pos_left hstrict hA
  rw [← hn, ← heq] at hmul
  nlinarith

private lemma same_side_pair (f : Fin 3 → ℝ) :
    ∃ i j, i ≠ j ∧ 0 ≤ f i * f j ∧ (f i) ^ 2 ≤ (f j) ^ 2 := by
  have hsign : 0 ≤ f 0 * f 1 ∨ 0 ≤ f 1 * f 2 ∨ 0 ≤ f 0 * f 2 := by
    rcases le_total 0 (f 0) with h₀ | h₀ <;>
      rcases le_total 0 (f 1) with h₁ | h₁ <;>
        rcases le_total 0 (f 2) with h₂ | h₂ <;>
          first | (left; nlinarith) | (right; left; nlinarith) | (right; right; nlinarith)
  have hpair (i j : Fin 3) (hij : i ≠ j) (hs : 0 ≤ f i * f j) :
      ∃ i j, i ≠ j ∧ 0 ≤ f i * f j ∧ (f i) ^ 2 ≤ (f j) ^ 2 := by
    rcases le_total ((f i) ^ 2) ((f j) ^ 2) with ho | ho
    · exact ⟨i, j, hij, hs, ho⟩
    · exact ⟨j, i, hij.symm, by simpa [mul_comm] using hs, ho⟩
  rcases hsign with h | h | h
  · exact hpair 0 1 (by decide) h
  · exact hpair 1 2 (by decide) h
  · exact hpair 0 2 (by decide) h

private lemma exists_off_line (s : Finset V) (hs : ¬ Collinear ℝ (s : Set V)) :
    ∃ p ∈ s, ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ p ∉ line[ℝ, a, b] := by
  classical
  by_contra! h
  apply hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using collinear_empty ℝ V
  by_cases hall : ∀ b ∈ s, b = a
  · exact (collinear_singleton ℝ a).subset (by simpa using hall)
  push Not at hall
  obtain ⟨b, hb, hba⟩ := hall
  rw [collinear_iff_of_mem ha]
  refine ⟨b - a, ?_⟩
  intro p hp
  obtain ⟨t, ht⟩ := mem_line.mp (h p hp a ha b hb hba.symm)
  exact ⟨t, by simpa [vadd_eq_add, add_comm] using ht⟩

/-- A finite noncollinear subset of a real inner product space has an ordinary line. -/
theorem exists_ordinary_line (s : Finset V) (hs : ¬ Collinear ℝ (s : Set V)) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∀ p ∈ s, p ∈ line[ℝ, a, b] → p = a ∨ p = b := by
  classical
  let T := (s ×ˢ s ×ˢ s).filter
    (fun q : V × V × V => q.2.1 ≠ q.2.2 ∧ q.1 ∉ line[ℝ, q.2.1, q.2.2])
  have hT (p a b : V) : (p, a, b) ∈ T ↔
      p ∈ s ∧ a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ p ∉ line[ℝ, a, b] := by
    simp [T, and_assoc]
  obtain ⟨p, hp, a, ha, b, hb, hab, hpab⟩ := exists_off_line s hs
  have hne : T.Nonempty := ⟨(p, a, b), (hT p a b).mpr ⟨hp, ha, hb, hab, hpab⟩⟩
  obtain ⟨⟨p, a, b⟩, hmem, hmin⟩ :=
    T.exists_min_image (fun q => heightSq q.1 q.2.1 q.2.2) hne
  obtain ⟨hp, ha, hb, hab, hpab⟩ := (hT p a b).mp hmem
  refine ⟨a, ha, b, hb, hab, ?_⟩
  intro c hc hcL
  by_contra! h
  let q : Fin 3 → V := ![a, b, c]
  have hqS (i) : q i ∈ s := by fin_cases i <;> assumption
  have hqL (i) : q i ∈ line[ℝ, a, b] := by
    fin_cases i
    · exact left_mem_affineSpan_pair ℝ a b
    · exact right_mem_affineSpan_pair ℝ a b
    · exact hcL
  have hq : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [q]
  let f : Fin 3 → ℝ := fun i => ⟪q i - p, b - a⟫
  obtain ⟨i, j, hij, hsign, horder⟩ := same_side_pair f
  have hpj : p ≠ q j := fun he => hpab (he ▸ hqL j)
  have hnew : (q i, p, q j) ∈ T := (hT _ _ _).mpr
    ⟨hqS i, hp, hqS j, hpj, off_line hpab (hqL i) (hqL j) (fun he => hij (hq he))⟩
  exact (not_lt_of_ge (hmin _ hnew))
    (heightSq_lt hab hpab (hqL i) (hqL j) hsign horder)

end SylvesterGallai

open Finset OMA.S_wp_dirac_motzkin_conjecture
open scoped BigOperators
private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Line := AffineSubspace ℝ Plane

noncomputable section
open Classical

private def pairLine (T : Finset Plane) : Line := affineSpan ℝ (T : Set Plane)
private def trace (S : Finset Plane) (L : Line) := S.filter (· ∈ L)
private def ordinaryPairs (S : Finset Plane) : Finset (Finset Plane) :=
  (S.powersetCard 2).filter fun (T : Finset Plane) => ∀ r ∈ S, Collinear ℝ (insert r (T : Set Plane)) → r ∈ T

private theorem pairPoints {T : Finset Plane} (h : T.card = 2) :
    ∃ a b : Plane, a ≠ b ∧ T = {a,b} ∧ pairLine T = line[ℝ,a,b] := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h
  exact ⟨a,b,hab,rfl,by simp [pairLine]⟩

private theorem pairFiber (S : Finset Plane) {L : Line} (hL : ∃ a b : Plane, L = line[ℝ,a,b]) :
    (S.powersetCard 2).filter (fun T => pairLine T = L) = (trace S L).powersetCard 2 := by
  ext T
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,h2⟩,he⟩
    refine ⟨fun x hx => mem_filter.mpr ⟨hs hx, ?_⟩, h2⟩
    rw [← he]
    exact subset_affineSpan ℝ _ hx
  · rintro ⟨hs,h2⟩
    refine ⟨⟨subset_trans hs (filter_subset _ _), h2⟩, ?_⟩
    obtain ⟨a,b,hab,hT,he⟩ := pairPoints h2
    obtain ⟨c,d,rfl⟩ := hL
    have ha := (mem_filter.mp (hs (show a ∈ T by simp [hT]))).2
    have hb := (mem_filter.mp (hs (show b ∈ T by simp [hT]))).2
    rw [he]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

private theorem ordinaryCriterion {S T : Finset Plane} (h : T ∈ S.powersetCard 2) :
    T ∈ ordinaryPairs S ↔ (trace S (pairLine T)).card = 2 := by
  obtain ⟨a,b,hab,hT,hline⟩ := pairPoints (mem_powersetCard.mp h).2
  have hsub : T ⊆ trace S (pairLine T) := fun x hx =>
    mem_filter.mpr ⟨(mem_powersetCard.mp h).1 hx, subset_affineSpan ℝ _ hx⟩
  have hc : ∀ r : Plane, Collinear ℝ (insert r (T : Set Plane)) ↔ r ∈ pairLine T := by
    intro r
    rw [hline, hT]
    simp only [coe_insert, coe_singleton]
    constructor
    · intro H
      exact H.mem_affineSpan_of_mem_of_ne (p₁ := a) (p₂ := b) (p₃ := r)
        (by simp) (by simp) (by simp) hab
    · exact collinear_insert_of_mem_affineSpan_pair
  have hcard : T.card = 2 := (mem_powersetCard.mp h).2
  constructor
  · intro hOrd
    have H := (mem_filter.mp hOrd).2
    have he : trace S (pairLine T) = T := Subset.antisymm
      (fun x hx => H x (mem_filter.mp hx).1 ((hc x).2 (mem_filter.mp hx).2)) hsub
    simpa [he] using hcard
  · intro h2
    have he := eq_of_subset_of_card_le hsub (h2.trans hcard.symm).le
    refine mem_filter.mpr ⟨h, fun r hr hcol => ?_⟩
    rw [he]
    exact mem_filter.mpr ⟨hr,(hc r).1 hcol⟩

private theorem ordinaryNonempty {S : Finset Plane} (hS : ¬ Collinear ℝ (S : Set Plane)) :
    0 < (ordinaryPairs S).card := by
  obtain ⟨a,ha,b,hb,hab,hord⟩ := SylvesterGallai.exists_ordinary_line S hS
  have hpair : ({a,b} : Finset Plane) ∈ S.powersetCard 2 := by
    simp [mem_powersetCard, hab, insert_subset_iff, ha, hb]
  apply card_pos.mpr
  refine ⟨{a,b}, mem_filter.mpr ⟨hpair, ?_⟩⟩
  intro r hr hcol
  have h : r ∈ line[ℝ,a,b] := by
    simp only [coe_insert, coe_singleton] at hcol
    exact hcol.mem_affineSpan_of_mem_of_ne (p₁ := a) (p₂ := b) (p₃ := r)
      (by simp) (by simp) (by simp) hab
  simpa using hord r hr h

private theorem fiveOnOneLine (S : Finset Plane) (c d : Plane) (hS : S.card = 7)
    (h5 : (trace S line[ℝ,c,d]).card = 5) :
    3 ≤ (ordinaryPairs S).card := by
  let M := line[ℝ,c,d]
  let U := trace S M
  have hsub : U ⊆ S := filter_subset _ _
  have htwo : (S \ U).card = 2 := by rw [card_sdiff_of_subset hsub, hS, h5]
  obtain ⟨a,b,hab,hoff⟩ := card_eq_two.mp htwo
  have h_off : ∀ p : Plane, p ∈ S ∧ p ∉ M ↔ p = a ∨ p = b := by
    intro p
    have he : p ∈ S ∧ p ∉ M ↔ p ∈ S \ U := by
      simp only [U, trace, mem_sdiff, mem_filter]
      tauto
    rw [he, hoff]
    simp
  obtain ⟨ha,ham⟩ := (h_off a).2 (Or.inl rfl)
  obtain ⟨hb,hbm⟩ := (h_off b).2 (Or.inr rfl)
  let good := U.filter (fun x => b ∉ line[ℝ,a,x])
  have hbad : (U.filter fun x => b ∈ line[ℝ,a,x]).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxU,hbx⟩ := mem_filter.mp hx
    obtain ⟨hyU,hby⟩ := mem_filter.mp hy
    have hxm : x ∈ M := (mem_filter.mp hxU).2
    have hym : y ∈ M := (mem_filter.mp hyU).2
    by_contra hxy
    have Lx : line[ℝ,a,b] = line[ℝ,a,x] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hbx hab
    have Ly : line[ℝ,a,b] = line[ℝ,a,y] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hby hab
    have hxL : x ∈ line[ℝ,a,b] := Lx.symm ▸ right_mem_affineSpan_pair ℝ a x
    have hyL : y ∈ line[ℝ,a,b] := Ly.symm ▸ right_mem_affineSpan_pair ℝ a y
    have hl := (affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hxy).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hxm hym hxy)
    apply ham
    change a ∈ line[ℝ,c,d]
    rw [← hl]
    exact left_mem_affineSpan_pair ℝ a b
  have hg := card_filter_add_card_filter_not (s := U) (fun x => b ∈ line[ℝ,a,x])
  change _ + good.card = U.card at hg
  rw [show U.card = 5 from h5] at hg
  have hgood : 3 ≤ good.card := by omega
  let f := fun x : Plane => ({a,x} : Finset Plane)
  apply hgood.trans
  have hf : Set.MapsTo f (good : Set Plane) (ordinaryPairs S : Set (Finset Plane)) := by
    intro x hx
    obtain ⟨hxU,hclean⟩ := mem_filter.mp hx
    obtain ⟨hxs,hxm⟩ := mem_filter.mp hxU
    have hax : a ≠ x := fun h => ham (h.symm ▸ hxm)
    apply mem_filter.mpr
    refine ⟨by simp [f, mem_powersetCard, hax, insert_subset_iff, ha, hxs], ?_⟩
    intro r hr hcol
    have hcol' : Collinear ℝ ({r,a,x} : Set Plane) := by simpa [f] using hcol
    have hrL : r ∈ line[ℝ,a,x] :=
      hcol'.mem_affineSpan_of_mem_of_ne (p₁ := a) (p₂ := x) (p₃ := r)
        (by simp) (by simp) (by simp) hax
    by_cases hrM : r ∈ M
    · have hrx : r = x := by
        by_contra hne
        have hl := (affineSpan_pair_eq_of_mem_of_mem_of_ne
          hrL (right_mem_affineSpan_pair ℝ a x) hne).symm.trans
            (affineSpan_pair_eq_of_mem_of_mem_of_ne hrM hxm hne)
        apply ham
        change a ∈ line[ℝ,c,d]
        rw [← hl]
        exact left_mem_affineSpan_pair ℝ a x
      simp [f, hrx]
    · rcases (h_off r).1 ⟨hr,hrM⟩ with rfl | rfl
      · simp [f]
      · exact (hclean hrL).elim
  have hi : (good : Set Plane).InjOn f := by
    intro x hx y hy hxy
    have hxM : x ∈ M := (mem_filter.mp (mem_filter.mp hx).1).2
    have hxa : x ≠ a := fun he => ham (he ▸ hxM)
    have hm : x ∈ f y := by rw [← hxy]; simp [f]
    simpa [f, hxa] using hm
  exact card_le_card_of_injOn f hf hi

theorem OMA.solution : OMA.R_wp_dirac_motzkin_conjecture_R1.H2 := by
  intro S hS hcard
  have hdef : ordinaryLines S = (ordinaryPairs S).card := by
    unfold ordinaryLines
    rw [← card_image_of_injective (ordinaryPairs S) (Finset.coe_injective (α := Plane))]
    apply congrArg Finset.card
    ext U
    simp only [Finset.bind_def, Finset.pure_def, Finset.sup_singleton_apply,
      mem_filter, mem_image, ordinaryPairs]
    constructor
    · rintro ⟨⟨T,hT,rfl⟩,hOrd⟩
      exact ⟨T,⟨hT,hOrd⟩,rfl⟩
    · rintro ⟨T,⟨hT,hOrd⟩,rfl⟩
      exact ⟨⟨T,hT,rfl⟩,hOrd⟩
  rw [hdef]
  let P := S.powersetCard 2
  let Ls := P.image pairLine
  have hw : ∀ L ∈ Ls, ∃ a b : Plane, L = line[ℝ,a,b] := by
    intro L hL
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hL
    obtain ⟨a,b,_,_,he⟩ := pairPoints (mem_powersetCard.mp hT).2
    exact ⟨a,b,he⟩
  by_cases h5 : ∃ L ∈ Ls, (trace S L).card = 5
  · obtain ⟨L,hL,hL5⟩ := h5
    obtain ⟨a,b,rfl⟩ := hw L hL
    exact fiveOnOneLine S a b hcard hL5
  have hsum : ∑ L ∈ Ls, (trace S L).card.choose 2 = 21 := by
    have h := card_eq_sum_card_image pairLine P
    rw [show P.card = 21 by simp [P, card_powersetCard, hcard]; decide] at h
    rw [h]
    exact sum_congr rfl fun L hL => by rw [pairFiber S (hw L hL), card_powersetCard]
  have hOrd : (ordinaryPairs S).card = ∑ L ∈ Ls, if (trace S L).card = 2 then 1 else 0 := by
    rw [card_eq_sum_card_fiberwise (f := pairLine) (s := ordinaryPairs S) (t := Ls)
      (fun T hT => mem_image_of_mem _ (mem_filter.mp hT).1)]
    apply sum_congr rfl
    intro L hL
    by_cases ht : (trace S L).card = 2
    · rw [if_pos ht]
      have he : (ordinaryPairs S).filter (fun T => pairLine T = L) =
          P.filter (fun T => pairLine T = L) := by
        ext T
        simp only [mem_filter]
        exact ⟨fun h => ⟨(mem_filter.mp h.1).1,h.2⟩, fun h =>
          ⟨(ordinaryCriterion h.1).2 (h.2.symm ▸ ht),h.2⟩⟩
      rw [he, pairFiber S (hw L hL), card_powersetCard, ht]
      decide
    · rw [if_neg ht]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro T hT
      obtain ⟨ho,he⟩ := mem_filter.mp hT
      exact ht (he ▸ (ordinaryCriterion (mem_filter.mp ho).1).1 ho)
  have hsumMod : (∑ L ∈ Ls, if (trace S L).card = 2 then 1 else 0) =
      ∑ L ∈ Ls, (trace S L).card.choose 2 % 3 := by
    apply sum_congr rfl
    intro L hL
    obtain ⟨T,hT,he⟩ := mem_image.mp hL
    have hlow : 2 ≤ (trace S L).card := by
      rw [← (mem_powersetCard.mp hT).2]
      exact card_le_card fun x hx => mem_filter.mpr
        ⟨(mem_powersetCard.mp hT).1 hx, he ▸ subset_affineSpan ℝ _ hx⟩
    have hupper : (trace S L).card < 7 := by
      have hle : trace S L ⊆ S := filter_subset _ _
      by_contra! hn
      have heq := eq_of_subset_of_card_le hle (show S.card ≤ (trace S L).card by omega)
      obtain ⟨a,b,rfl⟩ := hw L hL
      apply hS
      have hcol : Collinear ℝ (line[ℝ,a,b] : Set Plane) := by
        rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
        refine ⟨b-a, fun x hx => ?_⟩
        obtain ⟨t,ht⟩ := SylvesterGallai.mem_line.mp hx
        exact ⟨t, by simpa [vadd_eq_add,add_comm] using ht⟩
      apply hcol.subset
      intro x hx
      have : x ∈ trace S line[ℝ,a,b] := by rwa [heq]
      exact (mem_filter.mp this).2
    have hne : (trace S L).card ≠ 5 := fun heq => h5 ⟨L,hL,heq⟩
    generalize (trace S L).card = m at hlow hupper hne ⊢
    interval_cases m <;> first | decide | omega
  have hmod : (ordinaryPairs S).card % 3 = 0 := calc
    _ = (∑ L ∈ Ls, (trace S L).card.choose 2 % 3) % 3 := by rw [hOrd, hsumMod]
    _ = (∑ L ∈ Ls, (trace S L).card.choose 2) % 3 := (sum_nat_mod _ _ _).symm
    _ = 0 := by rw [hsum]
  have hp := ordinaryNonempty hS
  omega

end
