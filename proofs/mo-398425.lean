import OMAStatements.S_mo_398425
import Mathlib

-- Problem: mo-398425
-- Upstream: https://mathoverflow.net/questions/398425
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_398425

open OMA.S_mo_398425

variable {α ι K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

omit [IsOrderedRing K] in
private theorem between_finite {R : Type*} (P Q : Finset R) (l u : R → K)
    (h : ∀ p ∈ P, ∀ q ∈ Q, l p ≤ u q) :
    ∃ t, (∀ p ∈ P, l p ≤ t) ∧ (∀ q ∈ Q, t ≤ u q) := by
  classical
  by_cases hp : P.Nonempty
  · obtain ⟨p, hp', he⟩ := Finset.exists_mem_eq_sup' hp l
    exact ⟨P.sup' hp l, fun i hi => Finset.le_sup' l hi,
      fun q hq => he ▸ h p hp' q hq⟩
  · by_cases hq : Q.Nonempty
    · exact ⟨Q.inf' hq u, fun p hp' => (hp ⟨p, hp'⟩).elim,
        fun q hq' => Finset.inf'_le u hq'⟩
    · exact ⟨0, fun p hp' => (hp ⟨p, hp'⟩).elim,
        fun q hq' => (hq ⟨q, hq'⟩).elim⟩

-- Eliminate one coordinate by comparing every lower bound with every upper bound.
-- The cone records the nonnegative combinations of the original inequalities.
private theorem finite_inequalities (T : Finset α)
    (S : Finset ((α → K) × K)) (C : Set ((α → K) × K))
    (hS : ∀ r ∈ S, r ∈ C)
    (hc : ∀ p ∈ C, ∀ q ∈ C, ∀ a b : K, 0 ≤ a → 0 ≤ b →
      ((fun x => a * p.1 x + b * q.1 x), a * p.2 + b * q.2) ∈ C)
    (hz : ∀ r ∈ C, (∀ x ∈ T, r.1 x = 0) → 0 ≤ r.2) :
    ∃ v : α → K, ∀ r ∈ S, (∑ x ∈ T, v x * r.1 x) ≤ r.2 := by
  classical
  induction T using Finset.induction_on generalizing S C with
  | empty =>
    exact ⟨0, fun r hr => by simpa using hz r (hS r hr) (by simp)⟩
  | @insert j T hj ih =>
    let P := S.filter fun r => r.1 j < 0
    let Q := S.filter fun r => 0 < r.1 j
    let combine := fun (p q : (α → K) × K) =>
      ((fun x => (-1 / p.1 j) * p.1 x + (1 / q.1 j) * q.1 x),
        (-1 / p.1 j) * p.2 + (1 / q.1 j) * q.2)
    let S' := (S.filter fun r => r.1 j = 0) ∪
      (P ×ˢ Q).image (fun pq => combine pq.1 pq.2)
    let C' : Set ((α → K) × K) := {r | r ∈ C ∧ r.1 j = 0}
    have hs' : ∀ r ∈ S', r ∈ C' := by
      intro r hr
      rcases Finset.mem_union.mp hr with hr | hr
      · exact ⟨hS r (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩
      · obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
        have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        refine ⟨hc p (hS p hp'.1) q (hS q hq'.1) _ _
          (div_nonneg_of_nonpos (by norm_num) hp'.2.le)
          (div_nonneg (by norm_num) hq'.2.le), ?_⟩
        dsimp [combine]
        rw [div_mul_cancel₀ _ (ne_of_lt hp'.2), div_mul_cancel₀ _ (ne_of_gt hq'.2)]
        ring
    obtain ⟨v, hv⟩ := ih S' C' hs'
      (fun p hp q hq a b ha hb => ⟨hc p hp.1 q hq.1 a b ha hb, by
        dsimp
        rw [hp.2, hq.2]
        ring⟩)
      (fun r hr hz' => hz r hr.1 (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hr.2
        · exact hz' x hx))
    let dot := fun r : (α → K) × K => ∑ x ∈ T, v x * r.1 x
    let bound := fun r : (α → K) × K => (r.2 - dot r) / r.1 j
    obtain ⟨t, htP, htQ⟩ := between_finite P Q bound bound (by
      intro p hp q hq
      have hh := hv (combine p q) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩))
      have he : (∑ x ∈ T, v x * (combine p q).1 x) =
          (-1 / p.1 j) * dot p + (1 / q.1 j) * dot q := by
        simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        dsimp [combine]
        ring
      rw [he] at hh
      change (-1 / p.1 j) * dot p + (1 / q.1 j) * dot q ≤
        (-1 / p.1 j) * p.2 + (1 / q.1 j) * q.2 at hh
      dsimp [bound]
      simp only [div_eq_mul_inv, neg_mul, one_mul] at hh ⊢
      linarith only [hh])
    refine ⟨Function.update v j t, ?_⟩
    intro r hr
    rw [Finset.sum_insert hj, Function.update_self]
    have he : (∑ x ∈ T, Function.update v j t x * r.1 x) = dot r := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Function.update_of_ne (show x ≠ j from fun h => hj (h ▸ hx))]
    rw [he]
    rcases lt_trichotomy (r.1 j) 0 with hn | hz' | hp
    · have h := htP r (Finset.mem_filter.mpr ⟨hr, hn⟩)
      exact le_sub_iff_add_le.mp ((div_le_iff_of_neg hn).mp h)
    · rw [hz', mul_zero, zero_add]
      exact hv r (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hz'⟩))
    · have h := htQ r (Finset.mem_filter.mpr ⟨hr, hp⟩)
      exact le_sub_iff_add_le.mp ((le_div_iff₀ hp).mp h)

-- If the target is outside the cone, impose a strict separation with margin one.
private theorem finite_cone (X : Finset α) (G : Finset ι) (w : ι → α → K) (ρ : α → K)
    (h : ∀ v : α → K, (∀ i ∈ G, 0 ≤ ∑ x ∈ X, v x * w i x) →
      0 ≤ ∑ x ∈ X, v x * ρ x) :
    ∃ c : ι → K, (∀ i ∈ G, 0 ≤ c i) ∧ (∀ x ∈ X, ρ x = ∑ i ∈ G, c i * w i x) := by
  classical
  let S := insert ((fun x => -ρ x), (-1 : K)) (G.image fun i => (w i, (0 : K)))
  let C : Set ((α → K) × K) := {r | ∃ (c : ι → K) (t : K),
    (∀ i ∈ G, 0 ≤ c i) ∧ 0 ≤ t ∧ r.2 = -t ∧
    ∀ x ∈ X, r.1 x = (∑ i ∈ G, c i * w i x) - t * ρ x}
  have hs : ∀ r ∈ S, r ∈ C := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨0, 1, by simp, by simp, rfl, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      refine ⟨fun j => if j = i then 1 else 0, 0, fun j _ => by dsimp; split <;> norm_num,
        le_rfl, (neg_zero).symm, fun x _ => ?_⟩
      dsimp
      simp [ite_mul, hi]
  have hc : ∀ p ∈ C, ∀ q ∈ C, ∀ a b : K, 0 ≤ a → 0 ≤ b →
      ((fun x => a * p.1 x + b * q.1 x), a * p.2 + b * q.2) ∈ C := by
    intro p hp q hq a b ha hb
    obtain ⟨c, t, hc, ht, hpt, hp⟩ := hp
    obtain ⟨d, s, hd, hs, hqs, hq⟩ := hq
    refine ⟨fun i => a * c i + b * d i, a * t + b * s, fun i hi => ?_,
      add_nonneg (mul_nonneg ha ht) (mul_nonneg hb hs), ?_, fun x hx => ?_⟩
    · exact add_nonneg (mul_nonneg ha (hc i hi)) (mul_nonneg hb (hd i hi))
    · dsimp
      rw [hpt, hqs]
      ring
    · dsimp
      rw [hp x hx, hq x hx]
      have he : (∑ i ∈ G, (a * c i + b * d i) * w i x) =
          a * (∑ i ∈ G, c i * w i x) + b * (∑ i ∈ G, d i * w i x) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [he]
      ring
  by_contra hn
  have hz : ∀ r ∈ C, (∀ x ∈ X, r.1 x = 0) → 0 ≤ r.2 := by
    intro r hr hz
    obtain ⟨c, t, hc, ht, hrt, hrc⟩ := hr
    by_cases hp : 0 < t
    · exfalso
      refine hn ⟨fun i => c i / t, fun i hi => div_nonneg (hc i hi) ht, fun x hx => ?_⟩
      have he : (∑ i ∈ G, c i * w i x) = t * ρ x :=
        sub_eq_zero.mp ((hrc x hx).symm.trans (hz x hx))
      calc
        ρ x = (∑ i ∈ G, c i * w i x) / t := by rw [he]; field_simp
        _ = _ := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ => by dsimp; rw [div_eq_mul_inv]; ring)
    · rw [hrt]
      exact neg_nonneg.mpr (le_of_not_gt hp)
  obtain ⟨v, hv⟩ := finite_inequalities X S C hs hc hz
  have hvw : ∀ i ∈ G, 0 ≤ ∑ x ∈ X, (-v x) * w i x := by
    intro i hi
    have hh := hv (w i, 0) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    simpa only [neg_mul, Finset.sum_neg_distrib, neg_nonneg] using hh
  have hh := hv ((fun x => -ρ x), -1) (Finset.mem_insert_self _ _)
  have hh' : (∑ x ∈ X, (-v x) * ρ x) ≤ -1 := by
    simpa only [mul_neg, neg_mul] using hh
  linarith only [h _ hvw, hh']

private theorem energy_nonneg (X : Finset α) (v : α → K) : 0 ≤ energy X v :=
  Finset.sum_nonneg fun x _ => mul_self_nonneg (v x)

private theorem eq_zero_of_energy_zero {X : Finset α} {v : α → K}
    (h : energy X v = 0) {x : α} (hx : x ∈ X) : v x = 0 := by
  have hh : v x * v x ≤ energy X v :=
    Finset.single_le_sum (f := fun y => v y * v y) (fun y _ => mul_self_nonneg (v y)) hx
  rw [h] at hh
  exact (mul_self_eq_zero.mp (le_antisymm hh (mul_self_nonneg _)))

private theorem length_nonneg {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {v : α → K}
    (hw : ∀ i ∈ G, ∀ x ∈ X, 0 ≤ w i x) (hv : ∀ x ∈ X, 0 ≤ v x) :
    0 ≤ familyLen X G hG w v :=
  (Finset.le_inf'_iff hG (f := fun i => curveLen X (w i) v)).mpr fun i hi =>
    Finset.sum_nonneg fun x hx => mul_nonneg (hv x hx) (hw i hi x hx)

private theorem energy_pos_of_length_pos {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {v : α → K} (h : 0 < familyLen X G hG w v) : 0 < energy X v := by
  refine lt_of_le_of_ne (energy_nonneg X v) (fun he => ?_)
  have hG' := hG
  obtain ⟨i, hi⟩ := hG'
  have hle : familyLen X G hG w v ≤ curveLen X (w i) v := Finset.inf'_le _ hi
  have hz : curveLen X (w i) v = 0 := by
    unfold curveLen
    exact Finset.sum_eq_zero fun x hx => by rw [eq_zero_of_energy_zero he.symm hx, zero_mul]
  exact (not_le_of_gt h) (hle.trans_eq hz)

private theorem length_add_smul (X : Finset α) (w v d : α → K) (t : K) :
    curveLen X w (fun x => v x + t * d x) = curveLen X w v + t * curveLen X w d := by
  unfold curveLen
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem energy_add_smul (X : Finset α) (v d : α → K) (t : K) :
    energy X (fun x => v x + t * d x) =
      energy X v + 2 * t * curveLen X v d + t ^ 2 * energy X d := by
  unfold curveLen energy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem length_scale (X : Finset α) (G : Finset ι) (hG : G.Nonempty)
    (w : ι → α → K) (v : α → K) (t : K) (ht : 0 ≤ t) :
    familyLen X G hG w (fun x => t * v x) = t * familyLen X G hG w v := by
  have he (i : ι) : curveLen X (w i) (fun x => t * v x) = t * curveLen X (w i) v := by
    simpa [curveLen] using length_add_smul X (w i) (fun _ => 0) v t
  apply le_antisymm
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hG (fun i => curveLen X (w i) v)
    unfold familyLen
    rw [hmin, ← he]
    exact Finset.inf'_le _ hi
  · apply (Finset.le_inf'_iff hG (f := fun i => curveLen X (w i) (fun x => t * v x))).mpr
    intro i hi
    rw [he]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le (fun i => curveLen X (w i) v) hi) ht

private theorem energy_scale (X : Finset α) (v : α → K) (t : K) :
    energy X (fun x => t * v x) = t ^ 2 * energy X v := by
  unfold energy
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem small_step {R : Type*} (S : Finset R) (a b : R → K) (B : K) (hB : 0 < B)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, a i = 0 → 0 ≤ b i) :
    ∃ T : K, 0 < T ∧ T ≤ B ∧ ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ S, 0 ≤ a i + t * b i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨B, hB, le_rfl, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨T, hT, hTB, hTS⟩ := ih
      (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    by_cases h : 0 ≤ b i
    · refine ⟨T, hT, hTB, fun t ht htT j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact add_nonneg (ha j (Finset.mem_insert_self _ _)) (mul_nonneg ht h)
      · exact hTS t ht htT j hj
    · have hbn := lt_of_not_ge h
      have hap : 0 < a i := lt_of_le_of_ne (ha i (Finset.mem_insert_self _ _))
        (fun he => h (hb i (Finset.mem_insert_self _ _) he.symm))
      refine ⟨min T (a i / -b i), lt_min hT (div_pos hap (neg_pos.mpr hbn)),
        (min_le_left _ _).trans hTB, fun t ht htT j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hh := (le_div_iff₀ (neg_pos.mpr hbn)).mp (htT.trans (min_le_right _ _))
        linarith only [hh]
      · exact hTS t ht (htT.trans (min_le_left _ _)) j hj

private theorem extremal_energy_min {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ v : α → K} (he : IsExtremal X G hG w ρ)
    (hL : 0 < familyLen X G hG w ρ) (hv : ∀ x ∈ X, 0 ≤ v x)
    (hLv : familyLen X G hG w ρ ≤ familyLen X G hG w v) :
    energy X ρ ≤ energy X v := by
  have ht := energy_pos_of_length_pos (hL.trans_le hLv)
  have hh := (div_le_div_iff₀ ht he.2.1).mp (he.2.2 v hv ht)
  have hp : familyLen X G hG w ρ ^ 2 ≤ familyLen X G hG w v ^ 2 :=
    pow_le_pow_left₀ hL.le hLv 2
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hp he.2.1.le).trans hh)
    (by positivity)

private theorem extremal_dual {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ : α → K}
    (hw : ∀ i ∈ G, ∀ x ∈ X, 0 ≤ w i x) (he : IsExtremal X G hG w ρ)
    (hL : 0 < familyLen X G hG w ρ) : SatisfiesBeurlingDual X G hG w ρ := by
  classical
  intro f hf
  by_contra hn
  -- At a zero coordinate, clipping negative values preserves the energy derivative.
  let d := fun x => if ρ x = 0 then max (f x) 0 else f x
  have hdf (x : α) : f x ≤ d x := by dsimp [d]; split <;> simp
  have heq : curveLen X ρ d = ∑ x ∈ X, f x * ρ x := by
    unfold curveLen
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ρ x = 0 <;> simp [d, hx]
  have hdot : curveLen X ρ d < 0 := by rw [heq]; exact lt_of_not_ge hn
  let B := -curveLen X ρ d / (energy X d + 1)
  have hden : 0 < energy X d + 1 := by linarith only [energy_nonneg X d]
  have hB : 0 < B := div_pos (neg_pos.mpr hdot) hden
  obtain ⟨T, hT, hTB, hTX⟩ := small_step X ρ d B hB he.1 (by
    intro x _ hx
    simp [d, hx])
  obtain ⟨t, ht, htT, htG⟩ := small_step G
    (fun i => curveLen X (w i) ρ - familyLen X G hG w ρ)
    (fun i => curveLen X (w i) d) T hT
    (fun i hi => sub_nonneg.mpr (Finset.inf'_le (fun i => curveLen X (w i) ρ) hi)) (by
      intro i hi hz
      exact (hf i hi (sub_eq_zero.mp hz)).trans (Finset.sum_le_sum
        fun x hx => mul_le_mul_of_nonneg_right (hdf x) (hw i hi x hx)))
  let v := fun x => ρ x + t * d x
  have hv : ∀ x ∈ X, 0 ≤ v x := hTX t ht.le htT
  have hLv : familyLen X G hG w ρ ≤ familyLen X G hG w v := by
    apply (Finset.le_inf'_iff hG (f := fun i => curveLen X (w i) v)).mpr
    intro i hi
    change _ ≤ curveLen X (w i) (fun x => ρ x + t * d x)
    rw [length_add_smul]
    have hh := htG t ht.le le_rfl i hi
    linarith only [hh]
  have hE := extremal_energy_min he hL hv hLv
  have ht' := (le_div_iff₀ hden).mp (htT.trans hTB : t ≤ B)
  have hneg : 2 * curveLen X ρ d + t * energy X d < 0 := by
    linarith only [ht', hdot, ht]
  have hh := mul_neg_of_pos_of_neg ht hneg
  change _ ≤ energy X (fun x => ρ x + t * d x) at hE
  rw [energy_add_smul] at hE
  nlinarith only [hE, hh]

private theorem dual_energy_bound {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ v : α → K} (h : SatisfiesBeurlingDual X G hG w ρ)
    (hLv : familyLen X G hG w ρ ≤ familyLen X G hG w v) :
    energy X ρ + energy X (fun x => v x - ρ x) ≤ energy X v := by
  let d := fun x => v x - ρ x
  have hv : (fun x => ρ x + (1 : K) * d x) = v := by ext x; simp [d]
  have hd : 0 ≤ curveLen X ρ d := h d (by
    intro i hi hmin
    have hh := hLv.trans (Finset.inf'_le (fun i => curveLen X (w i) v) hi)
    have hsum := length_add_smul X (w i) ρ d 1
    rw [hv, hmin, one_mul] at hsum
    linarith only [hh, hsum])
  have he := energy_add_smul X ρ d 1
  rw [hv] at he
  simp only [mul_one, one_pow, one_mul] at he
  linarith only [he, hd]

private theorem dual_extremal {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ : α → K}
    (hw : ∀ i ∈ G, ∀ x ∈ X, 0 ≤ w i x) (hρ : ∀ x ∈ X, 0 ≤ ρ x)
    (hE : 0 < energy X ρ) (hL : 0 < familyLen X G hG w ρ)
    (h : SatisfiesBeurlingDual X G hG w ρ) : IsExtremal X G hG w ρ := by
  refine ⟨hρ, hE, fun σ hσ hEσ => ?_⟩
  let a := familyLen X G hG w ρ
  let b := familyLen X G hG w σ
  change b ^ 2 / energy X σ ≤ a ^ 2 / energy X ρ
  have hb : 0 ≤ b := length_nonneg hw hσ
  by_cases hz : b = 0
  · simp [hz, div_nonneg (sq_nonneg a) hE.le]
  have hp := lt_of_le_of_ne hb (Ne.symm hz)
  let v := fun x => a / b * σ x
  have hv : familyLen X G hG w v = a := by
    dsimp [v]
    rw [length_scale X G hG w σ _ (div_nonneg hL.le hb)]
    exact div_mul_cancel₀ _ hz
  have hh := dual_energy_bound h (show a ≤ familyLen X G hG w v by rw [hv])
  have hh' : energy X ρ ≤ energy X v := by
    linarith only [hh, energy_nonneg X (fun x => v x - ρ x)]
  change energy X ρ ≤ energy X (fun x => a / b * σ x) at hh'
  rw [energy_scale, div_pow] at hh'
  apply (div_le_div_iff₀ hEσ hE).mpr
  rw [div_mul_eq_mul_div] at hh'
  simpa only [mul_comm] using (le_div_iff₀ (pow_pos hp 2)).mp hh'

private theorem extremal_unique {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ σ : α → K} (hw : ∀ i ∈ G, ∀ x ∈ X, 0 ≤ w i x)
    (hρ : IsExtremal X G hG w ρ) (hσ : IsExtremal X G hG w σ)
    (hLρ : 0 < familyLen X G hG w ρ) (hLσ : 0 < familyLen X G hG w σ) :
    ∀ x ∈ X, σ x = (familyLen X G hG w σ / familyLen X G hG w ρ) * ρ x := by
  let a := familyLen X G hG w ρ
  let b := familyLen X G hG w σ
  let v := fun x => b / a * ρ x
  have hv : familyLen X G hG w v = b := by
    dsimp [v]
    rw [length_scale X G hG w ρ _ (div_nonneg hLσ.le hLρ.le)]
    exact div_mul_cancel₀ _ hLρ.ne'
  have hh := dual_energy_bound (extremal_dual hw hσ hLσ)
    (show b ≤ familyLen X G hG w v by rw [hv])
  have hmul := (div_le_div_iff₀ hσ.2.1 hρ.2.1).mp (hρ.2.2 σ hσ.1 hσ.2.1)
  have hev : energy X v ≤ energy X σ := by
    change energy X (fun x => b / a * ρ x) ≤ energy X σ
    rw [energy_scale, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hLρ 2)]
    exact hmul.trans_eq (mul_comm _ _)
  have he : energy X (fun x => v x - σ x) = 0 := by
    apply le_antisymm _ (energy_nonneg _ _)
    linarith only [hh, hev]
  intro x hx
  exact (sub_eq_zero.mp (eq_zero_of_energy_zero he hx)).symm

private theorem dual_conic {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ : α → K}
    (h : SatisfiesBeurlingDual X G hG w ρ) : InMinimalConicHull X G hG w ρ := by
  classical
  let M := G.filter fun i => curveLen X (w i) ρ = familyLen X G hG w ρ
  obtain ⟨c, hc, he⟩ := finite_cone X M w ρ (by
    intro v hv
    exact h v fun i hi hm => hv i (Finset.mem_filter.mpr ⟨hi, hm⟩))
  refine ⟨fun i => if i ∈ M then c i else 0, fun i _ => ?_, fun i hi hn => ?_, fun x hx => ?_⟩
  · dsimp
    split_ifs with hm
    · exact hc i hm
    · exact le_rfl
  · have hm : i ∉ M := fun hm => hn (Finset.mem_filter.mp hm).2
    exact if_neg hm
  · rw [he x hx]
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]

private theorem conic_pairing {X : Finset α} {G : Finset ι} {w : ι → α → K}
    {c : ι → K} {r : α → K} (v : α → K)
    (hrep : ∀ x ∈ X, r x = ∑ i ∈ G, c i * w i x) :
    curveLen X r v = ∑ i ∈ G, c i * curveLen X (w i) v := by
  unfold curveLen
  calc
    (∑ x ∈ X, v x * r x) = ∑ x ∈ X, ∑ i ∈ G, c i * (v x * w i x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hrep x hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum X _ _).symm

private theorem conic_dual {X : Finset α} {G : Finset ι} {hG : G.Nonempty}
    {w : ι → α → K} {ρ : α → K}
    (h : InMinimalConicHull X G hG w ρ) : SatisfiesBeurlingDual X G hG w ρ := by
  obtain ⟨c, hc, hs, hrep⟩ := h
  intro v hv
  change 0 ≤ curveLen X ρ v
  rw [conic_pairing v hrep]
  apply Finset.sum_nonneg
  intro i hi
  by_cases hm : curveLen X (w i) ρ = familyLen X G hG w ρ
  · exact mul_nonneg (hc i hi) (hv i hi hm)
  · rw [hs i hi hm, zero_mul]

end OMA.Aux_mo_398425

open OMA.S_mo_398425 OMA.Aux_mo_398425 in
theorem OMA.solution : type_of% @OMA.S_mo_398425.main := by
  intro α ι K _ _ _ X G hG w hw
  refine ⟨?_, fun ρ σ => extremal_unique hw⟩
  intro ρ hρ hE hL
  refine ⟨⟨fun h => extremal_dual hw h hL, dual_extremal hw hρ hE hL⟩,
    ⟨dual_conic, conic_dual⟩, ?_⟩
  rintro ⟨c, hc, hs, hrep⟩
  have hmass : (∑ i ∈ G, c i) = energy X ρ / familyLen X G hG w ρ := by
    apply (eq_div_iff hL.ne').mpr
    rw [Finset.sum_mul]
    change _ = curveLen X ρ ρ
    rw [conic_pairing ρ hrep]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hm : curveLen X (w i) ρ = familyLen X G hG w ρ
    · rw [hm]
    · simp only [hs i hi hm, zero_mul]
  refine ⟨c, hc, hs, fun x hx => ?_, hmass, fun he => ?_⟩
  · calc
      ρ x * ρ x = ρ x * (∑ i ∈ G, c i * w i x) :=
        congrArg (fun z => ρ x * z) (hrep x hx)
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
  · rw [hmass, he, div_self hL.ne']
