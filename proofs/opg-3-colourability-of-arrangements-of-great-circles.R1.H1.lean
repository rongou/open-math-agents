import OMAReductions.R_opg_3_colourability_of_arrangements_of_great_circles_R1

-- Credit: @mrcoven94

open OMA.S_opg_3_colourability_of_arrangements_of_great_circles (OnCircle IsVertex IsArc)
open OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1

namespace Equator

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {u v w p q r : E}

-- Two other normals give coordinates on the plane perpendicular to u.
private noncomputable def turn (v w p q : E) : ℝ :=
  inner ℝ v p * inner ℝ w q - inner ℝ w p * inner ℝ v q

private lemma turn_swap (v w p q : E) : turn v w q p = -turn v w p q := by
  unfold turn
  ring

private lemma parallel_of_turn_zero (h : LinearIndependent ℝ ![u, v, w])
    (hp : OnCircle u p) (hr : inner ℝ u r = 0) (hz : turn v w p r = 0) :
    ∃ a : ℝ, r = a • p := by
  unfold turn at hz
  suffices ∃ a : ℝ, inner ℝ v r = a * inner ℝ v p ∧ inner ℝ w r = a * inner ℝ w p by
    obtain ⟨a, hv, hw⟩ := this
    refine ⟨a, sub_eq_zero.mp (eq_zero_of_inner_three_zero h ?_ ?_ ?_)⟩ <;>
      simp only [inner_sub_right, real_inner_smul_right, hr, hp.2, hv, hw, mul_zero, sub_self]
  by_cases hv : inner ℝ v p = 0
  · have hw : inner ℝ w p ≠ 0 := by
      intro hw
      have hn := hp.1
      rw [eq_zero_of_inner_three_zero h hp.2 hv hw, norm_zero] at hn
      exact zero_ne_one hn
    rw [hv, zero_mul, zero_sub, neg_eq_zero] at hz
    exact ⟨inner ℝ w r / inner ℝ w p, by rw [hv, mul_zero, (mul_eq_zero.mp hz).resolve_left hw],
      (div_mul_cancel₀ _ hw).symm⟩
  · refine ⟨inner ℝ v r / inner ℝ v p, (div_mul_cancel₀ _ hv).symm, ?_⟩
    field_simp
    linear_combination hz

private lemma resolve (h : LinearIndependent ℝ ![u, v, w])
    (hp : OnCircle u p) (hq : OnCircle u q) (hr : OnCircle u r)
    {b : ℝ} (hb : turn v w p r = b * turn v w p q) :
    ∃ a : ℝ, r = a • p + b • q := by
  have hz : turn v w p (r - b • q) = 0 := by
    simp only [turn, inner_sub_right, real_inner_smul_right] at hb ⊢
    linear_combination hb
  obtain ⟨a, ha⟩ := parallel_of_turn_zero h hp
    (by simp only [inner_sub_right, real_inner_smul_right, hr.2, hq.2, mul_zero, sub_self]) hz
  exact ⟨a, sub_eq_iff_eq_add.mp ha⟩

variable {k : ℕ} {n : Fin k → E} {i : Fin k}

private abbrev General (n : Fin k → E) :=
  ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i, n j, n l]

private lemma turn_ne (h : LinearIndependent ℝ ![u, v, w])
    (hp : OnCircle u p) (hq : OnCircle u q) (ha : IsArc n p q) : turn v w p q ≠ 0 := by
  intro hz
  obtain ⟨a, ha'⟩ := parallel_of_turn_zero h hp hq.2 hz
  have hn := hq.1
  rw [ha', norm_smul, hp.1, mul_one, Real.norm_eq_abs] at hn
  rcases eq_or_eq_neg_of_abs_eq hn with e | e
  · exact ha.1 (by rw [ha', e, one_smul])
  · exact ha.2.1 (by rw [ha', e, neg_one_smul])

private lemma empty_arc (hk : 3 ≤ k) (hn : General n)
    (hp : OnCircle (n i) p) (hq : OnCircle (n i) q) (ha : IsArc n p q)
    (hr : OnCircle (n i) r) (hrv : IsVertex n r)
    {a b : ℝ} (ha' : 0 < a) (hb : 0 < b) (he : r = a • p + b • q) : False := by
  obtain ⟨hne, hopp, m, hpm, hqm, hno⟩ := ha
  have him : i = m := by
    by_contra h
    exact (two_circles_antipodal hk hn h hp hpm hq hqm).elim (fun e => hne e.symm) hopp
  subst m
  exact hno r hrv hr ⟨a, b, ha', hb, he⟩

-- Two neighbours on the same side of p cannot both be consecutive to p.
private lemma unique_side (hk : 3 ≤ k) (hn : General n)
    (h : LinearIndependent ℝ ![n i, v, w]) (hp : OnCircle (n i) p)
    (hq : OnCircle (n i) q) (hr : OnCircle (n i) r)
    (hqv : IsVertex n q) (hrv : IsVertex n r) (ha : IsArc n p q) (hc : IsArc n p r)
    {b : ℝ} (hb : 0 < b) (he : turn v w p r = b * turn v w p q) : q = r := by
  obtain ⟨a, e⟩ := resolve h hp hq hr he
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · exfalso
    refine empty_arc hk hn hp hr hc hq hqv (div_pos (neg_pos.mpr hneg) hb) (inv_pos.mpr hb) ?_
    rw [e, smul_add, inv_smul_smul₀ hb.ne', ← add_assoc, smul_smul, ← add_smul,
      div_eq_inv_mul, mul_neg, neg_add_cancel, zero_smul, zero_add]
  · rw [zero_smul, zero_add] at e
    have hnorm := hr.1
    rw [e, norm_smul, hq.1, mul_one, Real.norm_eq_abs, abs_of_pos hb] at hnorm
    rw [e, hnorm, one_smul]
  · exact (empty_arc hk hn hp hq ha hr hrv hpos hb e).elim

-- Both northern arcs must follow the same second circle through p.
-- On that circle the turns from p are proportional to northern height.
private lemma unique_north (hk : 3 ≤ k) (hn : General n) (hp : OnCircle (n i) p)
    (hq : 0 < inner ℝ (n i) q) (hr : 0 < inner ℝ (n i) r)
    (hqv : IsVertex n q) (hrv : IsVertex n r) (ha : IsArc n p q) (hc : IsArc n p r) :
    q = r := by
  obtain ⟨j, hpj, hqj, _⟩ := ha.2.2
  obtain ⟨m, hpm, hrm, _⟩ := hc.2.2
  have hij : i ≠ j := by rintro rfl; exact hq.ne' hqj.2
  have him : i ≠ m := by rintro rfl; exact hr.ne' hrm.2
  have hjm : j = m := by
    by_contra h
    exact no_three_circles hn hij him h hp hpj hpm
  subst m
  obtain ⟨l, hil, hjl⟩ := exists_third_index hk i j
  refine unique_side hk hn (hn j i l hij.symm hjl hil) hpj hqj hrm hqv hrv ha hc (div_pos hr hq) ?_
  simp only [turn, hp.2, zero_mul, zero_sub]
  field_simp

-- At a zero, use the sign just after p in the positive direction.
private noncomputable def side (u v w z p : E) : ℤ := by
  classical
  exact if inner ℝ z p = 0 then
    if ∃ r, OnCircle u r ∧ 0 < turn v w p r ∧ 0 < inner ℝ z r then 1 else -1
  else if 0 < inner ℝ z p then 1 else -1

private lemma side_at_zero (h : LinearIndependent ℝ ![u, v, w])
    (hp : OnCircle u p) (hq : OnCircle u q) (ht : 0 < turn v w p q)
    {z : E} (hz : inner ℝ z p = 0) :
    side u v w z p = if 0 < inner ℝ z q then 1 else -1 := by
  classical
  have iff_pos : (∃ r, OnCircle u r ∧ 0 < turn v w p r ∧ 0 < inner ℝ z r) ↔
      0 < inner ℝ z q := by
    constructor
    · rintro ⟨r, hr, hd, hpos⟩
      obtain ⟨a, e⟩ := resolve h hp hq hr (div_mul_cancel₀ (turn v w p r) ht.ne').symm
      rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, hz, mul_zero,
        zero_add] at hpos
      exact pos_of_mul_pos_right hpos (div_pos hd ht).le
    · exact fun hpos => ⟨q, hq, ht, hpos⟩
  simp only [side, if_pos hz, iff_pos]

private noncomputable def parity (n : Fin k → E) (i : Fin k) (v w p : E) : ℤ :=
  ∏ j ∈ Finset.univ.erase i, side (n i) v w (n j) p

-- Only the circle through the arriving endpoint changes sign along an arc.
private lemma parity_flip (hk : 3 ≤ k) (hn : General n)
    (h : LinearIndependent ℝ ![n i, v, w]) (hp : OnCircle (n i) p) (hq : OnCircle (n i) q)
    (hqv : IsVertex n q) (ha : IsArc n p q) (ht : 0 < turn v w p q) :
    parity n i v w p = -parity n i v w q := by
  obtain ⟨l, hli, hql⟩ : ∃ l, l ≠ i ∧ OnCircle (n l) q := by
    obtain ⟨a, b, hab, hqa, hqb⟩ := hqv
    by_cases e : a = i
    · exact ⟨b, e ▸ hab.symm, hqb⟩
    · exact ⟨a, e, hqa⟩
  have hpl : inner ℝ (n l) p ≠ 0 := by
    intro hz
    exact (two_circles_antipodal hk hn hli.symm hp ⟨hp.1, hz⟩ hq hql).elim
      (fun e => ha.1 e.symm) ha.2.1
  have ht' : 0 < turn v w q (-p) := by
    have e : turn v w q (-p) = turn v w p q := by
      simp only [turn, inner_neg_right]
      ring
    rwa [e]
  have hflip : side (n i) v w (n l) p = -side (n i) v w (n l) q := by
    rw [side_at_zero h hq (onCircle_neg hp) ht' hql.2, inner_neg_right]
    simp only [side, if_neg hpl]
    rcases lt_or_gt_of_ne hpl with hneg | hpos
    · rw [if_neg hneg.not_gt, if_pos (neg_pos.mpr hneg)]
    · rw [if_pos hpos, if_neg (neg_nonpos.mpr hpos.le).not_gt, neg_neg]
  have hl : l ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hli, Finset.mem_univ _⟩
  unfold parity
  rw [← Finset.mul_prod_erase _ _ hl, ← Finset.mul_prod_erase _ (fun j => side (n i) v w (n j) q) hl,
    hflip, neg_mul]
  congr 2
  refine Finset.prod_congr rfl ?_
  intro j hj
  obtain ⟨hjl, hj⟩ := Finset.mem_erase.mp hj
  have hji := (Finset.mem_erase.mp hj).1
  have hqj : inner ℝ (n j) q ≠ 0 := fun hz =>
    no_three_circles hn hji hjl hli.symm ⟨hq.1, hz⟩ hq hql
  by_cases hpj : inner ℝ (n j) p = 0
  · rw [side_at_zero h hp hq ht hpj]
    simp only [side, if_neg hqj]
  · have he : 0 < inner ℝ (n j) p ↔ 0 < inner ℝ (n j) q := by
      constructor
      · intro hpos
        exact lt_of_le_of_ne (le_of_not_gt fun hneg => no_arc_across_equator j hpos hneg ha) hqj.symm
      · intro hpos
        exact lt_of_le_of_ne (le_of_not_gt fun hneg =>
          no_arc_across_equator j hpos hneg (isArc_symm ha)) (Ne.symm hpj)
    simp only [side, if_neg hpj, if_neg hqj, he]

private lemma parity_ne_zero (n : Fin k → E) (i : Fin k) (v w p : E) :
    parity n i v w p ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  unfold side
  split_ifs <;> norm_num

-- Encode the two available colours by a bit. Reverse the encoding on one side.
private def pick (a : Fin 3) (s t : Bool) : Fin 3 := if s = t then a + 1 else a + 2

private lemma pick_ne : ∀ a s t, pick a s t ≠ a := by decide

private lemma pick_flip : ∀ a s s' t, s ≠ s' → pick a s t ≠ pick a s' t := by decide

private lemma pick_other : ∀ a b s, a ≠ b → pick a s (decide (pick a s true = b)) = b := by
  decide

-- Copy the successor bit when the forbidden colours agree. Otherwise choose
-- the successor's forbidden colour. These rules are monotone, even on cycles.
private lemma colour {α : Type} (next : α → α) (ban : α → Fin 3) (s : α → Bool) :
    ∃ c : α → Fin 3, (∀ p, c p ≠ ban p) ∧ ∀ p, s p ≠ s (next p) → c p ≠ c (next p) := by
  classical
  let F : (α → Prop) →o (α → Prop) :=
    { toFun := fun t p => if ban p = ban (next p) then t (next p)
        else pick (ban p) (s p) true = ban (next p)
      monotone' := by
        intro x y h p
        dsimp only
        split
        · exact h (next p)
        · exact le_rfl }
  let c := fun p => pick (ban p) (s p) (decide (F.lfp p))
  refine ⟨c, fun p => pick_ne _ _ _, ?_⟩
  intro p hs
  have he : F.lfp p = (if ban p = ban (next p) then F.lfp (next p)
      else pick (ban p) (s p) true = ban (next p)) := congrFun F.map_lfp.symm p
  by_cases h : ban p = ban (next p)
  · rw [if_pos h] at he
    simp only [c, he, h]
    exact pick_flip _ _ _ _ hs
  · have hc : c p = ban (next p) := by
      rw [if_neg h] at he
      simp only [c, he]
      exact pick_other _ _ _ h
    rw [hc]
    exact (pick_ne _ _ _).symm

-- Extend a single-valued relation arbitrarily where it has no value.
private lemma selectNeighbour (R : E → E → Prop)
    (hu : ∀ p q r, R p q → R p r → q = r) :
    ∃ f : E → E, ∀ p q, R p q → f p = q := by
  classical
  refine ⟨fun p => if h : ∃ q, R p q then h.choose else p, ?_⟩
  intro p q hq
  have h : ∃ q, R p q := ⟨q, hq⟩
  simp only [dif_pos h]
  exact hu p _ _ h.choose_spec hq

-- Direct each equatorial arc by positive turn. Each vertex then has at most
-- one successor, and the product of signs alternates along every directed arc.
private lemma colour_equator (hk : 3 ≤ k) (hn : General n) (i : Fin k) (ban : E → Fin 3) :
    ∃ c : E → Fin 3, (∀ p, c p ≠ ban p) ∧
      ∀ p q, IsVertex n p → IsVertex n q → OnCircle (n i) p → OnCircle (n i) q →
        IsArc n p q → c p ≠ c q := by
  obtain ⟨j, hij, _⟩ := exists_third_index hk i i
  obtain ⟨l, hil, hjl⟩ := exists_third_index hk i j
  have h := hn i j l hij hil hjl
  let d := turn (n j) (n l)
  let R := fun p q => OnCircle (n i) p ∧ OnCircle (n i) q ∧ IsVertex n q ∧ IsArc n p q ∧ 0 < d p q
  have hu : ∀ p q r, R p q → R p r → q = r := by
    rintro p q r ⟨hp, hq, hqv, ha, hdq⟩ ⟨_, hr, hrv, hc, hdr⟩
    exact unique_side hk hn h hp hq hr hqv hrv ha hc (div_pos hdr hdq) (div_mul_cancel₀ _ hdq.ne').symm
  obtain ⟨next, hnext⟩ := selectNeighbour R hu
  let s := fun p => decide (0 < parity n i (n j) (n l) p)
  obtain ⟨c, hc, hcol⟩ := colour next ban s
  have forward : ∀ p q, R p q → c p ≠ c q := by
    intro p q he
    rw [← hnext p q he]
    apply hcol
    rw [hnext p q he]
    obtain ⟨hp, hq, hqv, ha, ht⟩ := he
    have hf := parity_flip hk hn h hp hq hqv ha ht
    have hz := parity_ne_zero n i (n j) (n l) q
    simp only [s, hf, ne_eq, decide_eq_decide]
    omega
  refine ⟨c, hc, ?_⟩
  intro p q hpv hqv hp hq ha
  rcases lt_or_gt_of_ne (turn_ne h hp hq ha) with ht | ht
  · exact (forward q p ⟨hq, hp, hpv, isArc_symm ha, by
      unfold d
      rw [turn_swap]
      exact neg_pos.mpr ht⟩).symm
  · exact forward p q ⟨hp, hq, hqv, ha, ht⟩

end Equator

open Equator

theorem OMA.solution : OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R1.H1 := by
  intro k n hk hn i
  have hk' : 3 ≤ k := by omega
  obtain ⟨north, hN⟩ := open_hemisphere_three_colorable hk' hn i
  let R := fun p q => OnCircle (n i) p ∧ IsVertex n q ∧ 0 < inner ℝ (n i) q ∧ IsArc n p q
  have hu : ∀ p q r, R p q → R p r → q = r := by
    rintro p q r ⟨hp, hqv, hq, ha⟩ ⟨_, hrv, hr, hc⟩
    exact unique_north hk' hn hp hq hr hqv hrv ha hc
  -- If there is no northern neighbour, forbidding an arbitrary colour is safe.
  obtain ⟨f, hf⟩ := selectNeighbour R hu
  obtain ⟨boundary, hban, hB⟩ := colour_equator hk' hn i (north ∘ f)
  have mixed : ∀ p q, R p q → boundary p ≠ north q := by
    intro p q he
    simpa only [Function.comp_apply, hf p q he] using hban p
  refine ⟨fun p => if 0 < inner ℝ (n i) p then north p else boundary p, ?_⟩
  intro p q hp hq hp0 hq0 ha
  obtain ⟨j, hpj, hqj, _⟩ := ha.2.2
  dsimp only
  split_ifs with hpos hqpos hqpos
  · exact hN p q hp hq hpos hqpos ha
  · exact (mixed q p ⟨⟨hqj.1, le_antisymm (le_of_not_gt hqpos) hq0⟩, hp, hpos, isArc_symm ha⟩).symm
  · exact mixed p q ⟨⟨hpj.1, le_antisymm (le_of_not_gt hpos) hp0⟩, hq, hqpos, ha⟩
  · exact hB p q hp hq ⟨hpj.1, le_antisymm (le_of_not_gt hpos) hp0⟩
      ⟨hqj.1, le_antisymm (le_of_not_gt hqpos) hq0⟩ ha
