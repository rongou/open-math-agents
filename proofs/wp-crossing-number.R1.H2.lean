import OMAReductions.R_wp_crossing_number_R1
import Mathlib

section PureBool

def sortedSign (b0 b1 b2 b3 : Bool) (i j k : Fin 4) : Int :=
  if i = 1 ∧ j = 2 ∧ k = 3 then (if b0 then 1 else -1)
  else if i = 0 ∧ j = 2 ∧ k = 3 then (if b1 then -1 else 1)
  else if i = 0 ∧ j = 1 ∧ k = 3 then (if b2 then 1 else -1)
  else if i = 0 ∧ j = 1 ∧ k = 2 then (if b3 then -1 else 1)
  else 0

def sideSign4 (b0 b1 b2 b3 : Bool) (i j k : Fin 4) : Int :=
  if i = j ∨ i = k ∨ j = k then 0
  else if i < j ∧ j < k then sortedSign b0 b1 b2 b3 i j k
  else if i < k ∧ k < j then -sortedSign b0 b1 b2 b3 i k j
  else if j < i ∧ i < k then -sortedSign b0 b1 b2 b3 j i k
  else if j < k ∧ k < i then sortedSign b0 b1 b2 b3 j k i
  else if k < i ∧ i < j then sortedSign b0 b1 b2 b3 k i j
  else -sortedSign b0 b1 b2 b3 k j i

def oppCountBool (b0 b1 b2 b3 : Bool) : ℕ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (Finset.univ.filter (fun k : Fin 4 => sideSign4 b0 b1 b2 b3 i j k = 1)).card *
    (Finset.univ.filter (fun k : Fin 4 => sideSign4 b0 b1 b2 b3 i j k = -1)).card

def inHullSignBool (b0 b1 b2 b3 : Bool) (q a b c : Fin 4) : Bool :=
  (decide (sideSign4 b0 b1 b2 b3 a b c = 1) && decide (sideSign4 b0 b1 b2 b3 q b c = 1) &&
    decide (sideSign4 b0 b1 b2 b3 a q c = 1) && decide (sideSign4 b0 b1 b2 b3 a b q = 1)) ||
  (decide (sideSign4 b0 b1 b2 b3 a b c = -1) && decide (sideSign4 b0 b1 b2 b3 q b c = -1) &&
    decide (sideSign4 b0 b1 b2 b3 a q c = -1) && decide (sideSign4 b0 b1 b2 b3 a b q = -1))

def convex4SignBool (b0 b1 b2 b3 : Bool) : Bool :=
  !inHullSignBool b0 b1 b2 b3 0 1 2 3 &&
  !inHullSignBool b0 b1 b2 b3 1 0 2 3 &&
  !inHullSignBool b0 b1 b2 b3 2 0 1 3 &&
  !inHullSignBool b0 b1 b2 b3 3 0 1 2

lemma bool_four_identity (b0 b1 b2 b3 : Bool)
    (h_not_all_true : ¬ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true))
    (h_not_all_false : ¬ (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false)) :
    (cond (convex4SignBool b0 b1 b2 b3) 2 0) + oppCountBool b0 b1 b2 b3 = 6 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  · exact absurd ⟨rfl, rfl, rfl, rfl⟩ h_not_all_false
  all_goals try decide
  · exact absurd ⟨rfl, rfl, rfl, rfl⟩ h_not_all_true

end PureBool

section Helpers
open OMA.S_wp_crossing_number
open scoped Classical

lemma side_self_left (p r : P) : side p p r = 0 := by unfold side; ring
lemma side_self_mid (p q : P) : side p q p = 0 := by unfold side; ring
lemma side_self_right (p q : P) : side p q q = 0 := by unfold side; ring
lemma side_swap12 (a b c : P) : side b a c = -side a b c := by unfold side; ring
lemma side_swap23 (a b c : P) : side a c b = -side a b c := by unfold side; ring
lemma side_swap13 (a b c : P) : side c b a = -side a b c := by unfold side; ring
lemma side_rot (a b c : P) : side b c a = side a b c := by unfold side; ring

lemma collinear_of_side_eq_zero {a b c : P} (hab : a ≠ b) (h : side a b c = 0) :
    Collinear ℝ ({a, b, c} : Set P) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun x hx => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | hxc
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · subst hxc
    unfold side at h
    by_cases h0 : b 0 - a 0 = 0
    · have h1 : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i <;> simp <;> linarith
      refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · simp [vadd_eq_add]; field_simp; linarith
      · simp [vadd_eq_add]; field_simp; ring
    · refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp [vadd_eq_add]; field_simp; ring
      · simp [vadd_eq_add]; field_simp; linarith

lemma side_eq_zero_of_collinear {a b c : P} (h : Collinear ℝ ({a, b, c} : Set P)) :
    side a b c = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v₀, hv⟩ := h
  obtain ⟨ra, hra⟩ := hv a (by simp)
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rc, hrc⟩ := hv c (by simp)
  unfold side
  simp [hra, hrb, hrc, vadd_eq_add]
  ring

lemma genPos_of_forall_side_ne_zero {B : Finset P}
    (h : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ b → a ≠ c → b ≠ c → side a b c ≠ 0) :
    GeneralPosition B := by
  intro T hTB hT3 hcol
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
  apply h a (hTB (by simp)) b (hTB (by simp)) c (hTB (by simp)) hab hac hbc
  exact side_eq_zero_of_collinear (by simpa using hcol)

lemma side_ne_zero_of_genPos {A : Finset P} (hA : GeneralPosition A)
    {a b c : P} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : side a b c ≠ 0 := by
  intro h0
  have hsub : ({a, b, c} : Finset P) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset P).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  exact hA {a, b, c} hsub hcard (by simpa using collinear_of_side_eq_zero hab h0)

lemma cramer_sum (q a b c : P) :
    side q b c + side a q c + side a b q = side a b c := by
  unfold side; ring

lemma cramer_coord0 (q a b c : P) :
    side q b c * a 0 + side a q c * b 0 + side a b q * c 0 = side a b c * q 0 := by
  unfold side; ring

lemma cramer_coord1 (q a b c : P) :
    side q b c * a 1 + side a q c * b 1 + side a b q * c 1 = side a b c * q 1 := by
  unfold side; ring

lemma mem_convexHull_three_iff {q a b c : P}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : side a b c ≠ 0)
    (ha : side q b c ≠ 0) (hb : side a q c ≠ 0) (hc : side a b q ≠ 0) :
    q ∈ convexHull ℝ ({a, b, c} : Set P) ↔
      (0 < side a b c ∧ 0 < side q b c ∧ 0 < side a q c ∧ 0 < side a b q) ∨
      (side a b c < 0 ∧ side q b c < 0 ∧ side a q c < 0 ∧ side a b q < 0) := by
  have hset : ({a, b, c} : Set P) = ↑({a, b, c} : Finset P) := by simp
  rw [hset, Finset.convexHull_eq]
  change (∃ w : P → ℝ, (∀ y ∈ ({a, b, c} : Finset P), 0 ≤ w y) ∧
    ∑ y ∈ ({a, b, c} : Finset P), w y = 1 ∧ ({a, b, c} : Finset P).centerMass w id = q) ↔ _
  constructor
  · rintro ⟨w, hw_nonneg, hw_sum, hw_cm⟩
    have hsum3 : ∑ y ∈ ({a, b, c} : Finset P), w y = w a + w b + w c := by
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
      · simp [hbc]
      · simp [hab, hac]
    have hcm3 : ({a, b, c} : Finset P).centerMass w id = w a • a + w b • b + w c • c := by
      simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
      · simp [hbc]
      · simp [hab, hac]
    rw [hsum3] at hw_sum
    rw [hcm3] at hw_cm
    have hq0 : q 0 = w a * a 0 + w b * b 0 + w c * c 0 := by rw [← hw_cm]; simp
    have hq1 : q 1 = w a * a 1 + w b * b 1 + w c * c 1 := by rw [← hw_cm]; simp
    have hwc_sub : w c = 1 - w a - w b := by linarith
    have hwa_sub : w a = 1 - w b - w c := by linarith
    have hwa_eq : side q b c = w a * side a b c := by unfold side; rw [hq0, hq1, hwc_sub]; ring
    have hwb_eq : side a q c = w b * side a b c := by unfold side; rw [hq0, hq1, hwc_sub]; ring
    have hwc_eq : side a b q = w c * side a b c := by unfold side; rw [hq0, hq1, hwa_sub]; ring
    have hwa_pos : 0 < w a := lt_of_le_of_ne (hw_nonneg a (by simp))
      (by intro H; apply ha; rw [hwa_eq, ← H, zero_mul])
    have hwb_pos : 0 < w b := lt_of_le_of_ne (hw_nonneg b (by simp))
      (by intro H; apply hb; rw [hwb_eq, ← H, zero_mul])
    have hwc_pos : 0 < w c := lt_of_le_of_ne (hw_nonneg c (by simp))
      (by intro H; apply hc; rw [hwc_eq, ← H, zero_mul])
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · right
      exact ⟨hneg, by rw [hwa_eq]; exact mul_neg_of_pos_of_neg hwa_pos hneg,
        by rw [hwb_eq]; exact mul_neg_of_pos_of_neg hwb_pos hneg,
        by rw [hwc_eq]; exact mul_neg_of_pos_of_neg hwc_pos hneg⟩
    · left
      exact ⟨hpos, by rw [hwa_eq]; exact mul_pos hwa_pos hpos,
        by rw [hwb_eq]; exact mul_pos hwb_pos hpos,
        by rw [hwc_eq]; exact mul_pos hwc_pos hpos⟩
  · intro hsigns
    let w : P → ℝ := fun y =>
      if y = a then side q b c / side a b c
      else if y = b then side a q c / side a b c
      else side a b q / side a b c
    have hwa : w a = side q b c / side a b c := by simp [w]
    have hwb : w b = side a q c / side a b c := by simp [w, hab.symm]
    have hwc : w c = side a b q / side a b c := by simp [w, hac.symm, hbc.symm]
    have hw_nonneg : ∀ y ∈ ({a, b, c} : Finset P), 0 ≤ w y := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · rw [hwa]; rcases hsigns with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
        · exact le_of_lt (div_pos h2 h1)
        · exact le_of_lt (div_pos_of_neg_of_neg h2 h1)
      · rw [hwb]; rcases hsigns with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
        · exact le_of_lt (div_pos h3 h1)
        · exact le_of_lt (div_pos_of_neg_of_neg h3 h1)
      · rw [hwc]; rcases hsigns with ⟨h1, _, _, h4⟩ | ⟨h1, _, _, h4⟩
        · exact le_of_lt (div_pos h4 h1)
        · exact le_of_lt (div_pos_of_neg_of_neg h4 h1)
    have hw_sum : ∑ y ∈ ({a, b, c} : Finset P), w y = 1 := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton, hwa, hwb, hwc]
      have hcs := cramer_sum q a b c
      field_simp
      linarith
    refine ⟨w, hw_nonneg, hw_sum, ?_⟩
    simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq]
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, hwa, hwb, hwc]
    ext i
    fin_cases i
    · simp
      have hc0 := cramer_coord0 q a b c
      field_simp
      linarith
    · simp
      have hc1 := cramer_coord1 q a b c
      field_simp
      linarith

lemma pos_iff_sign {x : ℝ} (hx : x ≠ 0) :
    (0 < x ↔ (if decide (0 < x) then (1 : Int) else -1) = 1) ∧
    (x < 0 ↔ (if decide (0 < x) then (1 : Int) else -1) = -1) := by
  constructor
  · by_cases h : 0 < x <;> simp [h]
  · by_cases h : 0 < x
    · simp [h]; linarith
    · simp [h]; exact lt_of_le_of_ne (le_of_not_gt h) hx

lemma neg_pos_iff_sign {x : ℝ} (hx : x ≠ 0) :
    (0 < -x ↔ (if decide (0 < x) then (-1 : Int) else 1) = 1) ∧
    (-x < 0 ↔ (if decide (0 < x) then (-1 : Int) else 1) = -1) := by
  constructor
  · by_cases h : 0 < x
    · simp [h]; linarith
    · simp [h]; have := lt_of_le_of_ne (le_of_not_gt h) hx; linarith
  · by_cases h : 0 < x <;> simp [h]

lemma neg_sign_bridge {x : ℝ} {s : Int}
    (h : (0 < x ↔ s = 1) ∧ (x < 0 ↔ s = -1)) :
    (0 < -x ↔ -s = 1) ∧ (-x < 0 ↔ -s = -1) := by
  constructor
  · rw [neg_pos, h.2]; omega
  · rw [neg_lt_zero, h.1]; omega

lemma four_point_identity {T : Finset P} (hT4 : T.card = 4) (hTgp : GeneralPosition T) :
    (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0) +
      (∑ x ∈ T, ∑ y ∈ T,
        (T.filter (fun r => 0 < side x y r)).card *
          (T.filter (fun r => side x y r < 0)).card) = 6 := by
  let e : Fin 4 ≃ T := (T.equivFinOfCardEq hT4).symm
  let p : Fin 4 → P := fun i => (e i).1
  have hp_mem : ∀ i, p i ∈ T := fun i => (e i).2
  have hp_inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have hT_eq : T = Finset.univ.image p := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, p]
    exact ⟨fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e i).2⟩
  have hp_side_ne : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k → side (p i) (p j) (p k) ≠ 0 :=
    fun hij hik hjk => side_ne_zero_of_genPos hTgp (hp_mem _) (hp_mem _) (hp_mem _)
      (hp_inj.ne hij) (hp_inj.ne hik) (hp_inj.ne hjk)
  let l0 : ℝ := side (p 1) (p 2) (p 3)
  let l1 : ℝ := -side (p 0) (p 2) (p 3)
  let l2 : ℝ := side (p 0) (p 1) (p 3)
  let l3 : ℝ := -side (p 0) (p 1) (p 2)
  have hl0 : l0 ≠ 0 := hp_side_ne (by decide) (by decide) (by decide)
  have hl1 : l1 ≠ 0 := neg_ne_zero.mpr (hp_side_ne (by decide) (by decide) (by decide))
  have hl2 : l2 ≠ 0 := hp_side_ne (by decide) (by decide) (by decide)
  have hl3 : l3 ≠ 0 := neg_ne_zero.mpr (hp_side_ne (by decide) (by decide) (by decide))
  have hl_sum : l0 + l1 + l2 + l3 = 0 := by simp only [l0, l1, l2, l3, side]; ring
  let b0 : Bool := decide (0 < l0)
  let b1 : Bool := decide (0 < l1)
  let b2 : Bool := decide (0 < l2)
  let b3 : Bool := decide (0 < l3)
  have h_not_all_true : ¬ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true) := by
    rintro ⟨h0, h1, h2, h3⟩
    simp only [b0, b1, b2, b3, decide_eq_true_eq] at h0 h1 h2 h3
    linarith
  have h_not_all_false : ¬ (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false) := by
    rintro ⟨h0, h1, h2, h3⟩
    simp only [b0, b1, b2, b3, decide_eq_false_iff_not, not_lt] at h0 h1 h2 h3
    have := lt_of_le_of_ne h0 hl0
    have := lt_of_le_of_ne h1 hl1
    have := lt_of_le_of_ne h2 hl2
    have := lt_of_le_of_ne h3 hl3
    linarith
  have h_sorted : ∀ {i j k : Fin 4}, i < j ∧ j < k →
      (0 < side (p i) (p j) (p k) ↔ sortedSign b0 b1 b2 b3 i j k = 1) ∧
      (side (p i) (p j) (p k) < 0 ↔ sortedSign b0 b1 b2 b3 i j k = -1) := by
    intro i j k hijk
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      dsimp only at hijk ⊢
      try (exfalso; revert hijk; decide)
    · change (0 < side (p 0) (p 1) (p 2) ↔ sortedSign b0 b1 b2 b3 0 1 2 = 1) ∧
        (side (p 0) (p 1) (p 2) < 0 ↔ sortedSign b0 b1 b2 b3 0 1 2 = -1)
      have heq : side (p 0) (p 1) (p 2) = -l3 := by simp [l3]
      rw [heq]; simpa [sortedSign, b3] using neg_pos_iff_sign hl3
    · simpa [sortedSign, b2, l2] using pos_iff_sign hl2
    · change (0 < side (p 0) (p 2) (p 3) ↔ sortedSign b0 b1 b2 b3 0 2 3 = 1) ∧
        (side (p 0) (p 2) (p 3) < 0 ↔ sortedSign b0 b1 b2 b3 0 2 3 = -1)
      have heq : side (p 0) (p 2) (p 3) = -l1 := by simp [l1]
      rw [heq]; simpa [sortedSign, b1] using neg_pos_iff_sign hl1
    · simpa [sortedSign, b0, l0] using pos_iff_sign hl0
  have h_sign : ∀ i j k : Fin 4,
      (0 < side (p i) (p j) (p k) ↔ sideSign4 b0 b1 b2 b3 i j k = 1) ∧
      (side (p i) (p j) (p k) < 0 ↔ sideSign4 b0 b1 b2 b3 i j k = -1) := by
    intro i j k
    unfold sideSign4
    split_ifs with hdup h1 h2 h3 h4 h5
    · rcases hdup with rfl | rfl | rfl
      · simp [side_self_left]
      · simp [side_self_mid]
      · simp [side_self_right]
    · exact h_sorted h1
    · rw [side_swap23]; exact neg_sign_bridge (h_sorted h2)
    · rw [side_swap12]; exact neg_sign_bridge (h_sorted h3)
    · rw [← side_rot]; exact h_sorted h4
    · rw [side_rot]; exact h_sorted h5
    · have h6 : k < j ∧ j < i := by omega
      rw [side_swap13]; exact neg_sign_bridge (h_sorted h6)
  have h_opp : (∑ x ∈ T, ∑ y ∈ T,
      (T.filter (fun r => 0 < side x y r)).card *
        (T.filter (fun r => side x y r < 0)).card) = oppCountBool b0 b1 b2 b3 := by
    rw [hT_eq]
    simp only [Finset.sum_image (fun _ _ _ _ h => hp_inj h)]
    unfold oppCountBool
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · rw [Finset.filter_image, Finset.card_image_of_injective _ hp_inj]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (h_sign i j k).1
    · rw [Finset.filter_image, Finset.card_image_of_injective _ hp_inj]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (h_sign i j k).2
  have h_inHull : ∀ {q a b c : Fin 4},
      q ≠ a → q ≠ b → q ≠ c → a ≠ b → a ≠ c → b ≠ c →
      (p q ∈ convexHull ℝ ({p a, p b, p c} : Set P) ↔
        inHullSignBool b0 b1 b2 b3 q a b c = true) := by
    intro q a b c hqa hqb hqc hab hac hbc
    rw [mem_convexHull_three_iff (hp_inj.ne hab) (hp_inj.ne hac) (hp_inj.ne hbc)
      (hp_side_ne hab hac hbc) (hp_side_ne hqb hqc hbc)
      (hp_side_ne hqa.symm hac hqc) (hp_side_ne hab hqa.symm hqb.symm)]
    unfold inHullSignBool
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
      (h_sign a b c).1, (h_sign a b c).2,
      (h_sign q b c).1, (h_sign q b c).2,
      (h_sign a q c).1, (h_sign a q c).2,
      (h_sign a b q).1, (h_sign a b q).2]
  have h_erase : ∀ m : Fin 4,
      ((T.erase (p m) : Finset P) : Set P) = ↑((Finset.univ.erase m).image p) := by
    intro m
    rw [hT_eq]
    congr 1
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨hne, i, rfl⟩
      exact ⟨i, fun him => hne (him ▸ rfl), rfl⟩
    · rintro ⟨i, him, rfl⟩
      exact ⟨hp_inj.ne him, i, rfl⟩
  have h_conv_iff : (∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P)) ↔
      convex4SignBool b0 b1 b2 b3 = true := by
    have hforall : (∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P)) ↔
        (∀ m : Fin 4, p m ∉ convexHull ℝ ((T.erase (p m) : Finset P) : Set P)) := by
      rw [hT_eq]
      simp
    rw [hforall, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ]
    simp only [IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have he0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have he2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have he3 : (Finset.univ.erase ((2 : Fin 3).succ)) = {0, 1, 2} := by decide
    have hs0 : ((T.erase (p 0) : Finset P) : Set P) = {p 1, p 2, p 3} := by
      rw [h_erase 0, he0]; simp
    have hs1 : ((T.erase (p 1) : Finset P) : Set P) = {p 0, p 2, p 3} := by
      rw [h_erase 1, he1]; simp
    have hs2 : ((T.erase (p 2) : Finset P) : Set P) = {p 0, p 1, p 3} := by
      rw [h_erase 2, he2]; simp
    have hs3 : ((T.erase (p ((2 : Fin 3).succ)) : Finset P) : Set P) = {p 0, p 1, p 2} := by
      rw [h_erase ((2 : Fin 3).succ), he3]; simp
    have hp3 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
    rw [hs0, hs1, hs2, hs3, hp3]
    rw [h_inHull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h_inHull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h_inHull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h_inHull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    unfold convex4SignBool
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true, and_assoc]
  have h_ite : (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0) =
      cond (convex4SignBool b0 b1 b2 b3) 2 0 := by
    cases hbool : convex4SignBool b0 b1 b2 b3
    · rw [if_neg]; · rfl
      rw [h_conv_iff, hbool]; decide
    · rw [if_pos]; · rfl
      rw [h_conv_iff, hbool]
  rw [h_ite, h_opp]
  exact bool_four_identity b0 b1 b2 b3 h_not_all_true h_not_all_false

noncomputable def oppQuads (S : Finset P) : Finset (P × P × P × P) :=
  (S ×ˢ S ×ˢ S ×ˢ S).filter (fun t => 0 < side t.1 t.2.1 t.2.2.1 ∧ side t.1 t.2.1 t.2.2.2 < 0)

noncomputable def score (S : Finset P) : ℕ :=
  ∑ p ∈ S, ∑ q ∈ S,
    (S.filter (fun r => 0 < side p q r)).card *
      (S.filter (fun r => side p q r < 0)).card

lemma sum_opp_eq_card_quads (S : Finset P) :
    score S = (oppQuads S).card := by
  unfold score
  have hmap : Set.MapsTo (fun t : P × P × P × P => (t.1, t.2.1))
      (oppQuads S : Set (P × P × P × P)) (((S ×ˢ S : Finset (P × P)) : Set (P × P))) := by
    intro t ht
    simp only [Finset.mem_coe, oppQuads, Finset.mem_filter, Finset.mem_product] at ht ⊢
    exact ⟨ht.1.1, ht.1.2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap, ← Finset.sum_product']
  refine Finset.sum_congr rfl ?_
  rintro ⟨p, q⟩ hpq
  simp only [Finset.mem_product] at hpq
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun t _ => t.2.2) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, oppQuads, Finset.mem_product, Prod.mk.injEq] at ht ⊢
    rcases ht with ⟨⟨⟨_, _, hr, hs⟩, hpos, hneg⟩, rfl, rfl⟩
    exact ⟨⟨hr, hpos⟩, ⟨hs, hneg⟩⟩
  · intro t1 ht1 t2 ht2 heq
    simp only [Finset.mem_filter, Prod.mk.injEq] at ht1 ht2
    ext <;> simp [ht1.2.1, ht1.2.2, ht2.2.1, ht2.2.2, heq]
  · rintro ⟨r, s⟩ hrs
    simp only [Finset.mem_product, Finset.mem_filter] at hrs
    refine ⟨(p, q, r, s), ?_, rfl⟩
    simp only [Finset.mem_filter, oppQuads, Finset.mem_product]
    exact ⟨⟨⟨hpq.1, hpq.2, hrs.1.1, hrs.2.1⟩, hrs.1.2, hrs.2.2⟩, trivial⟩

lemma card_quad_set_eq_four {p q r s : P}
    (hpos : 0 < side p q r) (hneg : side p q s < 0) :
    ({p, q, r, s} : Finset P).card = 4 := by
  have hpq : p ≠ q := by rintro rfl; rw [side_self_left] at hpos; linarith
  have hpr : p ≠ r := by rintro rfl; rw [side_self_mid] at hpos; linarith
  have hqr : q ≠ r := by rintro rfl; rw [side_self_right] at hpos; linarith
  have hps : p ≠ s := by rintro rfl; rw [side_self_mid] at hneg; linarith
  have hqs : q ≠ s := by rintro rfl; rw [side_self_right] at hneg; linarith
  have hrs : r ≠ s := by rintro rfl; linarith
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hrs]
  · simp [hqr, hqs]
  · simp [hpq, hpr, hps]

lemma crossing_identity (A : Finset P) (hA : GeneralPosition A) :
    2 * rectCross A + score A = 6 * A.card.choose 4 := by
  rw [sum_opp_eq_card_quads A]
  let quadSet : P × P × P × P → Finset P := fun t => {t.1, t.2.1, t.2.2.1, t.2.2.2}
  have hmap : Set.MapsTo quadSet
      (oppQuads A : Set (P × P × P × P)) (A.powersetCard 4 : Set (Finset P)) := by
    intro t ht
    simp only [Finset.mem_coe, oppQuads, Finset.mem_filter, Finset.mem_product] at ht
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, card_quad_set_eq_four ht.2.1 ht.2.2⟩
    intro x hx
    simp only [quadSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ht.1.1
    · exact ht.1.2.1
    · exact ht.1.2.2.1
    · exact ht.1.2.2.2
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfiber : ∀ T ∈ A.powersetCard 4,
      ((oppQuads A).filter (fun t => quadSet t = T)).card =
        ∑ x ∈ T, ∑ y ∈ T,
          (T.filter (fun r => 0 < side x y r)).card *
            (T.filter (fun r => side x y r < 0)).card := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    change _ = score T
    rw [sum_opp_eq_card_quads T]
    congr 1
    ext ⟨p, q, r, s⟩
    simp only [Finset.mem_filter, oppQuads, Finset.mem_product, quadSet]
    constructor
    · rintro ⟨⟨_, hpos, hneg⟩, rfl⟩
      exact ⟨⟨by simp, by simp, by simp, by simp⟩, hpos, hneg⟩
    · rintro ⟨⟨hp, hq, hr, hs⟩, hpos, hneg⟩
      have hsub : ({p, q, r, s} : Finset P) ⊆ T := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have heqT : ({p, q, r, s} : Finset P) = T :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hT.2, card_quad_set_eq_four hpos hneg])
      exact ⟨⟨⟨hT.1 hp, hT.1 hq, hT.1 hr, hT.1 hs⟩, hpos, hneg⟩, heqT⟩
  rw [Finset.sum_congr rfl hfiber]
  have hrect : 2 * rectCross A =
      ∑ T ∈ A.powersetCard 4,
        if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0 := by
    unfold rectCross
    have hcf : (((A.powersetCard 4).filter (fun T : Finset P =>
        ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P))).card) =
      ∑ T ∈ A.powersetCard 4,
        if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hcf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> ring
  rw [hrect, ← Finset.sum_add_distrib]
  have hterm : ∀ T ∈ A.powersetCard 4,
      (if ∀ x ∈ T, x ∉ convexHull ℝ ((T.erase x : Finset P) : Set P) then 2 else 0) +
        (∑ x ∈ T, ∑ y ∈ T,
          (T.filter (fun r => 0 < side x y r)).card *
            (T.filter (fun r => side x y r < 0)).card) = 6 := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    exact four_point_identity hT.2 (fun S hST => hA S (hST.trans hT.1))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]

/-! ### Part 1: Minimal Hull Subset & Four Extreme Points -/

lemma mem_finset_convexHull_iff {S : Finset P} {x : P} :
    x ∈ convexHull ℝ ((S : Finset P) : Set P) ↔
      ∃ w : P → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = 1 ∧ ∑ y ∈ S, w y • y = x := by
  rw [Finset.convexHull_eq]
  change (∃ w : P → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = 1 ∧ S.centerMass w id = x) ↔ _
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    refine ⟨w, h1, h2, ?_⟩
    simpa [Finset.centerMass, h2] using h3
  · rintro ⟨w, h1, h2, h3⟩
    refine ⟨w, h1, h2, ?_⟩
    simpa [Finset.centerMass, h2] using h3

lemma extreme_of_mem_min_hull {A E : Finset P} (hEA : E ⊆ A)
    (hEhull : (A : Set P) ⊆ convexHull ℝ ((E : Finset P) : Set P))
    (hEmin : ∀ E' ⊆ A, (A : Set P) ⊆ convexHull ℝ ((E' : Finset P) : Set P) → E.card ≤ E'.card)
    {v : P} (hv : v ∈ E) :
    v ∉ convexHull ℝ ((A.erase v : Finset P) : Set P) := by
  intro hv_hull
  rw [mem_finset_convexHull_iff] at hv_hull
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := hv_hull
  have hex : ∀ a ∈ A.erase v, ∃ c : P → ℝ,
      (∀ e ∈ E, 0 ≤ c e) ∧ ∑ e ∈ E, c e = 1 ∧ ∑ e ∈ E, c e • e = a := by
    intro a ha
    have haA : (a : P) ∈ (A : Set P) := Finset.mem_coe.mpr (Finset.mem_of_mem_erase ha)
    exact mem_finset_convexHull_iff.mp (hEhull haA)
  let c : P → P → ℝ := fun a =>
    if ha : a ∈ A.erase v then Classical.choose (hex a ha) else fun _ => 0
  have hc_nonneg : ∀ a ∈ A.erase v, ∀ e ∈ E, 0 ≤ c a e := by
    intro a ha; simp only [c, dif_pos ha]; exact (Classical.choose_spec (hex a ha)).1
  have hc_sum : ∀ a ∈ A.erase v, ∑ e ∈ E, c a e = 1 := by
    intro a ha; simp only [c, dif_pos ha]; exact (Classical.choose_spec (hex a ha)).2.1
  have hc_eq : ∀ a ∈ A.erase v, ∑ e ∈ E, c a e • e = a := by
    intro a ha; simp only [c, dif_pos ha]; exact (Classical.choose_spec (hex a ha)).2.2
  have hc_lt_one : ∀ a ∈ A.erase v, c a v < 1 := by
    intro a ha
    have hne : a ≠ v := Finset.ne_of_mem_erase ha
    by_contra hge
    have hge' : 1 ≤ c a v := le_of_not_gt hge
    have hsplit : c a v + ∑ e ∈ E.erase v, c a e = 1 := by
      rw [Finset.add_sum_erase E (fun e => c a e) hv, hc_sum a ha]
    have hrest_nonneg : 0 ≤ ∑ e ∈ E.erase v, c a e :=
      Finset.sum_nonneg fun e he => hc_nonneg a ha e (Finset.mem_of_mem_erase he)
    have hrest_zero : ∑ e ∈ E.erase v, c a e = 0 := by linarith
    have hc_one : c a v = 1 := by linarith
    have hall_zero : ∀ e ∈ E.erase v, c a e = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e he =>
        hc_nonneg a ha e (Finset.mem_of_mem_erase he)).mp hrest_zero
    have ha_eq_v : a = v := by
      rw [← hc_eq a ha, ← Finset.add_sum_erase E (fun e => c a e • e) hv, hc_one, one_smul]
      have h0 : ∑ e ∈ E.erase v, c a e • e = 0 :=
        Finset.sum_eq_zero fun e he => by rw [hall_zero e he, zero_smul]
      rw [h0, add_zero]
    exact hne ha_eq_v
  let W : ℝ := ∑ a ∈ A.erase v, w a * c a v
  have h1W_pos : 0 < 1 - W := by
    have h1W_eq : 1 - W = ∑ a ∈ A.erase v, w a * (1 - c a v) := by
      simp only [W, mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
    rw [h1W_eq]
    obtain ⟨a₀, ha₀, hwa₀⟩ : ∃ a₀ ∈ A.erase v, 0 < w a₀ := by
      by_contra hall
      have h0 : ∑ a ∈ A.erase v, w a = 0 :=
        Finset.sum_eq_zero fun a ha =>
          le_antisymm (le_of_not_gt fun hpos => hall ⟨a, ha, hpos⟩) (hw_nonneg a ha)
      linarith
    have hpos₀ : 0 < w a₀ * (1 - c a₀ v) := mul_pos hwa₀ (sub_pos.mpr (hc_lt_one a₀ ha₀))
    have hle₀ : w a₀ * (1 - c a₀ v) ≤ ∑ a ∈ A.erase v, w a * (1 - c a v) :=
      Finset.single_le_sum (f := fun a => w a * (1 - c a v))
        (fun a ha => mul_nonneg (hw_nonneg a ha) (sub_nonneg.mpr (hc_lt_one a ha).le)) ha₀
    exact lt_of_lt_of_le hpos₀ hle₀
  have hv_expand : v = ∑ e ∈ E, (∑ a ∈ A.erase v, w a * c a e) • e := by
    calc v = ∑ a ∈ A.erase v, w a • a := hw_eq.symm
      _ = ∑ a ∈ A.erase v, w a • (∑ e ∈ E, c a e • e) :=
          Finset.sum_congr rfl fun a ha => by rw [hc_eq a ha]
      _ = ∑ a ∈ A.erase v, ∑ e ∈ E, (w a * c a e) • e :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun e _ => (mul_smul _ _ _).symm
      _ = ∑ e ∈ E, ∑ a ∈ A.erase v, (w a * c a e) • e := Finset.sum_comm
      _ = ∑ e ∈ E, (∑ a ∈ A.erase v, w a * c a e) • e :=
          Finset.sum_congr rfl fun e _ => (Finset.sum_smul).symm
  have hv_in_erase : v ∈ convexHull ℝ ((E.erase v : Finset P) : Set P) := by
    rw [mem_finset_convexHull_iff]
    refine ⟨fun e => (∑ a ∈ A.erase v, w a * c a e) / (1 - W), ?_, ?_, ?_⟩
    · intro e he
      exact div_nonneg (Finset.sum_nonneg fun a ha =>
        mul_nonneg (hw_nonneg a ha) (hc_nonneg a ha e (Finset.mem_of_mem_erase he))) h1W_pos.le
    · have htot : ∑ e ∈ E, ∑ a ∈ A.erase v, w a * c a e = 1 := by
        rw [Finset.sum_comm]
        calc ∑ a ∈ A.erase v, ∑ e ∈ E, w a * c a e
            = ∑ a ∈ A.erase v, w a * (∑ e ∈ E, c a e) :=
              Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ a ∈ A.erase v, w a * 1 :=
              Finset.sum_congr rfl fun a ha => by rw [hc_sum a ha]
          _ = 1 := by simp [hw_sum]
      have herase_sum : ∑ e ∈ E.erase v, ∑ a ∈ A.erase v, w a * c a e = 1 - W := by
        have hsp := Finset.add_sum_erase E (fun e => ∑ a ∈ A.erase v, w a * c a e) hv
        linarith
      rw [← Finset.sum_div, herase_sum, div_self (ne_of_gt h1W_pos)]
    · have hsp := Finset.add_sum_erase E (fun e => (∑ a ∈ A.erase v, w a * c a e) • e) hv
      rw [← hv_expand] at hsp
      have hsub_smul : (1 - W) • v = ∑ e ∈ E.erase v, (∑ a ∈ A.erase v, w a * c a e) • e := by
        rw [sub_smul, one_smul]
        exact (eq_sub_of_add_eq' hsp).symm
      calc ∑ e ∈ E.erase v, ((∑ a ∈ A.erase v, w a * c a e) / (1 - W)) • e
          = ∑ e ∈ E.erase v, (1 - W)⁻¹ • ((∑ a ∈ A.erase v, w a * c a e) • e) :=
            Finset.sum_congr rfl fun e _ => by rw [div_eq_inv_mul, mul_smul]
        _ = (1 - W)⁻¹ • ∑ e ∈ E.erase v, (∑ a ∈ A.erase v, w a * c a e) • e :=
            (Finset.smul_sum).symm
        _ = (1 - W)⁻¹ • ((1 - W) • v) := by rw [hsub_smul]
        _ = v := inv_smul_smul₀ (ne_of_gt h1W_pos) v
  have hE_sub : (E : Set P) ⊆ convexHull ℝ ((E.erase v : Finset P) : Set P) := by
    intro x hx
    rw [Finset.mem_coe] at hx
    by_cases hxv : x = v
    · exact hxv ▸ hv_in_erase
    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hx⟩))
  have hA_sub : (A : Set P) ⊆ convexHull ℝ ((E.erase v : Finset P) : Set P) :=
    hEhull.trans (convexHull_min hE_sub (convex_convexHull ℝ _))
  have hle := hEmin (E.erase v) ((Finset.erase_subset v E).trans hEA) hA_sub
  have hcard := Finset.card_erase_of_mem hv
  have hpos : 1 ≤ E.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

lemma card_pos_neg_line {A : Finset P} (hA : GeneralPosition A)
    {p q : P} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    (A.filter (fun x => 0 < side p q x)).card +
      (A.filter (fun x => side p q x < 0)).card = A.card - 2 := by
  let R := (A.erase p).erase q
  have hpos_eq : A.filter (fun x => 0 < side p q x) = R.filter (fun x => 0 < side p q x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase, R]
    refine ⟨fun ⟨hxA, h⟩ => ⟨⟨?_, ?_, hxA⟩, h⟩, fun ⟨⟨_, _, hxA⟩, h⟩ => ⟨hxA, h⟩⟩
    · rintro rfl; rw [side_self_right] at h; linarith
    · rintro rfl; rw [side_self_mid] at h; linarith
  have hneg_eq : A.filter (fun x => side p q x < 0) = R.filter (fun x => side p q x < 0) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase, R]
    refine ⟨fun ⟨hxA, h⟩ => ⟨⟨?_, ?_, hxA⟩, h⟩, fun ⟨⟨_, _, hxA⟩, h⟩ => ⟨hxA, h⟩⟩
    · rintro rfl; rw [side_self_right] at h; linarith
    · rintro rfl; rw [side_self_mid] at h; linarith
  rw [hpos_eq, hneg_eq]
  have hdisj : Disjoint (R.filter (fun x => 0 < side p q x))
      (R.filter (fun x => side p q x < 0)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; linarith
  have hunion : R.filter (fun x => 0 < side p q x) ∪
      R.filter (fun x => side p q x < 0) = R := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hxR => ?_⟩
    have hxq : x ≠ q := (Finset.mem_erase.mp hxR).1
    have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).1
    have hxA : x ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR)
    have hne := side_ne_zero_of_genPos hA hp hq hxA hpq hxp.symm hxq.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨hxR, hlt⟩
    · exact Or.inl ⟨hxR, hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hq' : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem hp]
  omega

lemma exists_four_extreme_split {A : Finset P} (hA : GeneralPosition A)
    (hno : ¬ ∃ T ⊆ A, T.card ≤ 3 ∧ (A : Set P) ⊆ convexHull ℝ ((T : Finset P) : Set P)) :
    4 ≤ A.card ∧
    ∃ p ∈ A, ∃ q ∈ A, ∃ r_pos ∈ A, ∃ r_neg ∈ A,
      p ∉ convexHull ℝ ((A.erase p : Finset P) : Set P) ∧
      q ∉ convexHull ℝ ((A.erase q : Finset P) : Set P) ∧
      0 < side p q r_pos ∧
      side p q r_neg < 0 ∧
      (A.card - 1) / 2 ≤ (A.filter (fun x => 0 < side p q x)).card := by
  let fam := A.powerset.filter (fun E => (A : Set P) ⊆ convexHull ℝ ((E : Finset P) : Set P))
  have hA_mem : A ∈ fam := by
    simp only [fam, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.Subset.refl A, subset_convexHull ℝ _⟩
  obtain ⟨E, hEfam, hEmin⟩ := Finset.exists_min_image fam Finset.card ⟨A, hA_mem⟩
  simp only [fam, Finset.mem_filter, Finset.mem_powerset] at hEfam hEmin
  rcases hEfam with ⟨hEA, hEhull⟩
  have hE4 : 4 ≤ E.card := by
    by_contra hlt
    exact hno ⟨E, hEA, by omega, hEhull⟩
  have hA4 : 4 ≤ A.card := hE4.trans (Finset.card_le_card hEA)
  refine ⟨hA4, ?_⟩
  obtain ⟨F, hFE, hF4⟩ := Finset.exists_subset_card_eq hE4
  have hFA : F ⊆ A := hFE.trans hEA
  have hFgp : GeneralPosition F := fun S hSF => hA S (hSF.trans hFA)
  have hsum_pos : 0 < ∑ x ∈ F, ∑ y ∈ F,
      (F.filter (fun r => 0 < side x y r)).card *
        (F.filter (fun r => side x y r < 0)).card := by
    have hid := four_point_identity hF4 hFgp
    split_ifs at hid <;> omega
  obtain ⟨p₀, hp₀F, hp₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
  obtain ⟨q₀, hq₀F, hq₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp₀_pos
  have hpos_ne : (F.filter (fun r => 0 < side p₀ q₀ r)).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero ( left_ne_zero_of_mul hq₀_pos ))
  have hneg_ne : (F.filter (fun r => side p₀ q₀ r < 0)).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero ( right_ne_zero_of_mul hq₀_pos ))
  obtain ⟨r₁, hr₁⟩ := hpos_ne
  obtain ⟨r₂, hr₂⟩ := hneg_ne
  simp only [Finset.mem_filter] at hr₁ hr₂
  have hp₀E : p₀ ∈ E := hFE hp₀F
  have hq₀E : q₀ ∈ E := hFE hq₀F
  have hp₀_ext := extreme_of_mem_min_hull hEA hEhull (fun E' h1 h2 => hEmin E' ⟨h1, h2⟩) hp₀E
  have hq₀_ext := extreme_of_mem_min_hull hEA hEhull (fun E' h1 h2 => hEmin E' ⟨h1, h2⟩) hq₀E
  have hp₀q₀ : p₀ ≠ q₀ := by rintro rfl; rw [side_self_left] at hr₁; linarith [hr₁.2]
  have hcards := card_pos_neg_line hA (hEA hp₀E) (hEA hq₀E) hp₀q₀
  by_cases hhalf : (A.card - 1) / 2 ≤ (A.filter (fun x => 0 < side p₀ q₀ x)).card
  · exact ⟨p₀, hEA hp₀E, q₀, hEA hq₀E, r₁, hFA hr₁.1, r₂, hFA hr₂.1,
      hp₀_ext, hq₀_ext, hr₁.2, hr₂.2, hhalf⟩
  · have hhalf' : (A.card - 1) / 2 ≤ (A.filter (fun x => side p₀ q₀ x < 0)).card := by omega
    have hswap_filter : A.filter (fun x => 0 < side q₀ p₀ x) =
        A.filter (fun x => side p₀ q₀ x < 0) := by
      ext x; simp only [Finset.mem_filter]; rw [side_swap12]
      constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩
    refine ⟨q₀, hEA hq₀E, p₀, hEA hp₀E, r₂, hFA hr₂.1, r₁, hFA hr₁.1,
      hq₀_ext, hp₀_ext, ?_, ?_, by rw [hswap_filter]; exact hhalf'⟩
    · rw [side_swap12]; linarith [hr₂.2]
    · rw [side_swap12]; linarith [hr₁.2]

/-! ### Part 2: Separating Linear Functional & Radial Slope Order -/

def linForm (a b : ℝ) (w : P) : ℝ := a * w 0 + b * w 1
def orthForm (a b : ℝ) (w : P) : ℝ := b * w 0 - a * w 1

noncomputable def raySlope (a b : ℝ) (v x : P) : ℝ :=
  orthForm a b (x - v) / (-linForm a b (x - v))

lemma isCompact_finset_convexHull (S : Finset P) :
    IsCompact (convexHull ℝ ((S : Finset P) : Set P)) := by
  let box : Set (S → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  let simpSet : Set (S → ℝ) := {w | (∀ y : S, 0 ≤ w y) ∧ ∑ y : S, w y = 1}
  have hclosed_simp : IsClosed simpSet := by
    have h1 : IsClosed {w : S → ℝ | ∀ y : S, 0 ≤ w y} := by
      have heq : {w : S → ℝ | ∀ y : S, 0 ≤ w y} = ⋂ y : S, {w : S → ℝ | 0 ≤ w y} := by
        ext w; simp
      rw [heq]
      exact isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)
    have h2 : IsClosed {w : S → ℝ | ∑ y : S, w y = 1} :=
      isClosed_eq (continuous_finsetSum _ fun y _ => continuous_apply y) continuous_const
    exact h1.inter h2
  have hsub_box : simpSet ⊆ box := by
    intro w hw y _
    refine ⟨hw.1 y, ?_⟩
    rw [← hw.2]
    exact Finset.single_le_sum (fun z _ => hw.1 z) (Finset.mem_univ y)
  have hcomp_simp : IsCompact simpSet := hbox.of_isClosed_subset hclosed_simp hsub_box
  let g : (S → ℝ) → P := fun w => ∑ y : S, w y • (y : P)
  have hg : Continuous g :=
    continuous_finsetSum _ fun y _ => (continuous_apply y).smul continuous_const
  have himg : g '' simpSet = convexHull ℝ ((S : Finset P) : Set P) := by
    ext x
    rw [Set.mem_image, mem_finset_convexHull_iff]
    constructor
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      refine ⟨fun z => if hz : z ∈ S then w ⟨z, hz⟩ else 0, ?_, ?_, ?_⟩
      · intro z hz; simp [hz, hw0 ⟨z, hz⟩]
      · rw [← hw1, ← Finset.sum_attach S, Finset.attach_eq_univ]
        exact Finset.sum_congr rfl fun y _ => by simp [y.2]
      · simp only [g]
        rw [← Finset.sum_attach S, Finset.attach_eq_univ]
        exact Finset.sum_congr rfl fun y _ => by simp [y.2]
    · rintro ⟨w, hw0, hw1, rfl⟩
      refine ⟨fun y => w y.1, ⟨fun y => hw0 y.1 y.2, ?_⟩, ?_⟩
      · rw [← hw1, ← Finset.sum_attach S, Finset.attach_eq_univ]
      · simp only [g]; rw [← Finset.sum_attach S, Finset.attach_eq_univ]
  rw [← himg]
  exact hcomp_simp.image hg

lemma exists_sep_linForm {S : Finset P} {v : P}
    (hv : v ∉ convexHull ℝ ((S : Finset P) : Set P)) :
    ∃ a b : ℝ, ∀ x ∈ S, linForm a b (x - v) < 0 := by
  have hclosed : IsClosed (convexHull ℝ ((S : Finset P) : Set P)) :=
    (isCompact_finset_convexHull S).isClosed
  have hconv : Convex ℝ (convexHull ℝ ((S : Finset P) : Set P)) := convex_convexHull ℝ _
  obtain ⟨φ, u, hu, hv'⟩ := geometric_hahn_banach_point_closed hconv hclosed hv
  let e0 : P := EuclideanSpace.single 0 1
  let e1 : P := EuclideanSpace.single 1 1
  refine ⟨-φ e0, -φ e1, fun x hx => ?_⟩
  have hx_lt : φ v < φ x := lt_trans hu (hv' x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)))
  have hdecomp : x - v = (x 0 - v 0) • e0 + (x 1 - v 1) • e1 := by
    ext i
    fin_cases i <;> simp [e0, e1]
  have hφ : φ (x - v) = (x 0 - v 0) * φ e0 + (x 1 - v 1) * φ e1 := by
    conv_lhs => rw [hdecomp]
    simp [map_add, map_smul, smul_eq_mul]
  have hsub : φ (x - v) = φ x - φ v := map_sub φ x v
  unfold linForm
  simp only [PiLp.sub_apply]
  linarith

lemma sq_add_sq_pos_of_linForm_neg {a b : ℝ} {w : P} (h : linForm a b w < 0) :
    0 < a ^ 2 + b ^ 2 := by
  by_contra hle
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  unfold linForm at h
  simp [ha, hb] at h

lemma side_mul_sq_eq_slope_det (a b : ℝ) (v x y : P) :
    (a ^ 2 + b ^ 2) * side v x y =
      (-linForm a b (x - v)) * orthForm a b (y - v) -
        (-linForm a b (y - v)) * orthForm a b (x - v) := by
  unfold linForm orthForm side
  simp only [PiLp.sub_apply]
  ring

lemma side_pos_iff_raySlope_lt {a b : ℝ} {v x y : P}
    (hx : linForm a b (x - v) < 0) (hy : linForm a b (y - v) < 0) :
    0 < side v x y ↔ raySlope a b v x < raySlope a b v y := by
  have hab : 0 < a ^ 2 + b ^ 2 := sq_add_sq_pos_of_linForm_neg hx
  have hfx : 0 < -linForm a b (x - v) := by linarith
  have hfy : 0 < -linForm a b (y - v) := by linarith
  unfold raySlope
  rw [div_lt_div_iff₀ hfx hfy]
  have hid := side_mul_sq_eq_slope_det a b v x y
  constructor <;> intro h
  · have hpos : 0 < (a ^ 2 + b ^ 2) * side v x y := mul_pos hab h
    linarith
  · nlinarith

lemma raySlope_injOn {S : Finset P} (hS : GeneralPosition S) {v : P} (hv : v ∈ S)
    {a b : ℝ} (hsep : ∀ x ∈ S.erase v, linForm a b (x - v) < 0) :
    ∀ x ∈ S.erase v, ∀ y ∈ S.erase v, raySlope a b v x = raySlope a b v y → x = y := by
  intro x hx y hy heq
  by_contra hxy
  have hxv : x ≠ v := Finset.ne_of_mem_erase hx
  have hyv : y ≠ v := Finset.ne_of_mem_erase hy
  have hne := side_ne_zero_of_genPos hS hv
    (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxv.symm hyv.symm hxy
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < side v y x := by rw [side_swap23]; linarith
    have := (side_pos_iff_raySlope_lt (hsep y hy) (hsep x hx)).mp hpos
    linarith
  · have := (side_pos_iff_raySlope_lt (hsep x hx) (hsep y hy)).mp hgt
    linarith

noncomputable def finsetRank (T : Finset P) (f : P → ℝ) (x : P) : ℕ :=
  (T.filter (fun y => f y < f x)).card

lemma finsetRank_lt_card {T : Finset P} {f : P → ℝ} {x : P} (hx : x ∈ T) :
    finsetRank T f x < T.card := by
  unfold finsetRank
  have hsub : T.filter (fun y => f y < f x) ⊆ T.erase x := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_erase] at hy ⊢
    exact ⟨fun h => by subst h; exact lt_irrefl _ hy.2, hy.1⟩
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hle
  omega

lemma finsetRank_strictMono {T : Finset P} {f : P → ℝ}
    {x y : P} (hx : x ∈ T) (hxy : f x < f y) :
    finsetRank T f x < finsetRank T f y := by
  unfold finsetRank
  have hx_not : x ∉ T.filter (fun z => f z < f x) := by simp
  have hsub : insert x (T.filter (fun z => f z < f x)) ⊆ T.filter (fun z => f z < f y) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_filter] at hz ⊢
    rcases hz with rfl | ⟨hzT, hzx⟩
    · exact ⟨hx, hxy⟩
    · exact ⟨hzT, lt_trans hzx hxy⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hx_not] at hle
  omega

lemma finsetRank_lt_iff {T : Finset P} {f : P → ℝ}
    (hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y)
    {x y : P} (hx : x ∈ T) (hy : y ∈ T) :
    finsetRank T f x < finsetRank T f y ↔ f x < f y := by
  constructor
  · intro hrk
    rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
    · exact hlt
    · rw [hinj x hx y hy heq] at hrk; exact absurd hrk (lt_irrefl _)
    · exact absurd (lt_trans hrk (finsetRank_strictMono hy hgt)) (lt_irrefl _)
  · exact finsetRank_strictMono hx

lemma finsetRank_injOn {T : Finset P} {f : P → ℝ}
    (hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y) :
    ∀ x ∈ T, ∀ y ∈ T, finsetRank T f x = finsetRank T f y → x = y := by
  intro x hx y hy heq
  rcases lt_trichotomy (f x) (f y) with hlt | hfeq | hgt
  · have := finsetRank_strictMono hx hlt; omega
  · exact hinj x hx y hy hfeq
  · have := finsetRank_strictMono hy hgt; omega

lemma image_finsetRank_eq_range {T : Finset P} {f : P → ℝ}
    (hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y) :
    T.image (finsetRank T f) = Finset.range T.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
    obtain ⟨x, hx, rfl⟩ := hk
    exact finsetRank_lt_card hx
  · rw [Finset.card_range, Finset.card_image_of_injOn (fun x hx y hy h =>
      finsetRank_injOn hinj x hx y hy h)]

lemma sum_vertex_eq_of_sep {S : Finset P} (hS : GeneralPosition S) {v : P} (hv : v ∈ S)
    {a b : ℝ} (hsep : ∀ x ∈ S.erase v, linForm a b (x - v) < 0) :
    (∑ x ∈ S.erase v,
      (S.filter (fun r => 0 < side v x r)).card *
        (S.filter (fun r => side v x r < 0)).card) =
      ∑ j ∈ Finset.range (S.erase v).card, ((S.erase v).card - 1 - j) * j := by
  let T := S.erase v
  let f := raySlope a b v
  have hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y := raySlope_injOn hS hv hsep
  have hterm : ∀ x ∈ T,
      (S.filter (fun r => 0 < side v x r)).card *
        (S.filter (fun r => side v x r < 0)).card =
        (T.card - 1 - finsetRank T f x) * finsetRank T f x := by
    intro x hx
    have hpos_eq : S.filter (fun r => 0 < side v x r) = T.filter (fun r => f x < f r) := by
      ext r; simp only [Finset.mem_filter, T, Finset.mem_erase]
      constructor
      · rintro ⟨hrS, hpos⟩
        have hrv : r ≠ v := by rintro rfl; rw [side_self_mid] at hpos; linarith
        have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hrv, hrS⟩
        exact ⟨⟨hrv, hrS⟩, (side_pos_iff_raySlope_lt (hsep x hx) (hsep r hrT)).mp hpos⟩
      · rintro ⟨⟨hrv, hrS⟩, hflt⟩
        have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hrv, hrS⟩
        exact ⟨hrS, (side_pos_iff_raySlope_lt (hsep x hx) (hsep r hrT)).mpr hflt⟩
    have hneg_eq : S.filter (fun r => side v x r < 0) = T.filter (fun r => f r < f x) := by
      ext r; simp only [Finset.mem_filter, T, Finset.mem_erase]
      constructor
      · rintro ⟨hrS, hneg⟩
        have hrv : r ≠ v := by rintro rfl; rw [side_self_mid] at hneg; linarith
        have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hrv, hrS⟩
        have hpos : 0 < side v r x := by rw [side_swap23]; linarith
        exact ⟨⟨hrv, hrS⟩, (side_pos_iff_raySlope_lt (hsep r hrT) (hsep x hx)).mp hpos⟩
      · rintro ⟨⟨hrv, hrS⟩, hflt⟩
        have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hrv, hrS⟩
        have hpos := (side_pos_iff_raySlope_lt (hsep r hrT) (hsep x hx)).mpr hflt
        rw [side_swap23] at hpos
        exact ⟨hrS, by linarith⟩
    rw [hpos_eq, hneg_eq]
    have hdisj : Disjoint (T.filter (fun r => f x < f r)) (T.filter (fun r => f r < f x)) := by
      rw [Finset.disjoint_filter]; intro r _ h1 h2; linarith
    have hunion : T.filter (fun r => f x < f r) ∪ T.filter (fun r => f r < f x) = T.erase x := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hrT, h⟩ | ⟨hrT, h⟩) <;>
          exact ⟨fun hrx => by subst hrx; exact lt_irrefl _ h, hrT⟩
      · rintro ⟨hrx, hrT⟩
        rcases lt_trichotomy (f r) (f x) with hlt | heq | hgt
        · exact Or.inr ⟨hrT, hlt⟩
        · exact absurd (hinj r hrT x hx heq) hrx
        · exact Or.inl ⟨hrT, hgt⟩
    have hsum_card : (T.filter (fun r => f x < f r)).card + finsetRank T f x = T.card - 1 := by
      unfold finsetRank
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hx]
    have hgt_card : (T.filter (fun r => f x < f r)).card = T.card - 1 - finsetRank T f x := by
      omega
    rw [hgt_card]; rfl
  rw [show S.erase v = T from rfl, Finset.sum_congr rfl hterm]
  rw [← image_finsetRank_eq_range hinj, Finset.sum_image (fun x hx y hy h =>
    finsetRank_injOn hinj x hx y hy h)]

/-! ### Part 3: Discrete Halving-Ray Jump Lemma & Halving Ray Construction -/

lemma score_split_vertex {S : Finset P} {v : P} (hv : v ∈ S) :
    score S =
      2 * (∑ x ∈ S.erase v,
        (S.filter (fun r => 0 < side v x r)).card *
          (S.filter (fun r => side v x r < 0)).card) +
      ∑ x ∈ S.erase v, ∑ y ∈ (S.erase v).erase x,
        (S.filter (fun r => 0 < side x y r)).card *
          (S.filter (fun r => side x y r < 0)).card := by
  let term : P → P → ℕ := fun x y =>
    (S.filter (fun r => 0 < side x y r)).card *
      (S.filter (fun r => side x y r < 0)).card
  have hself : ∀ x : P, term x x = 0 := by
    intro x; simp [term, side_self_left]
  have hswap : ∀ x y : P, term y x = term x y := by
    intro x y
    have h1 : S.filter (fun r => 0 < side y x r) = S.filter (fun r => side x y r < 0) := by
      ext r; simp only [Finset.mem_filter]; rw [side_swap12]
      constructor <;> rintro ⟨hr, h⟩ <;> exact ⟨hr, by linarith⟩
    have h2 : S.filter (fun r => side y x r < 0) = S.filter (fun r => 0 < side x y r) := by
      ext r; simp only [Finset.mem_filter]; rw [side_swap12]
      constructor <;> rintro ⟨hr, h⟩ <;> exact ⟨hr, by linarith⟩
    simp only [term, h1, h2, mul_comm]
  change (∑ x ∈ S, ∑ y ∈ S, term x y) =
    2 * (∑ x ∈ S.erase v, term v x) + ∑ x ∈ S.erase v, ∑ y ∈ (S.erase v).erase x, term x y
  rw [← Finset.add_sum_erase S (fun x => ∑ y ∈ S, term x y) hv]
  have hv_row : ∑ y ∈ S, term v y = ∑ x ∈ S.erase v, term v x := by
    rw [← Finset.add_sum_erase S (fun y => term v y) hv, hself v, zero_add]
  have hrest_rows : ∀ x ∈ S.erase v,
      ∑ y ∈ S, term x y = term v x + ∑ y ∈ (S.erase v).erase x, term x y := by
    intro x hx
    rw [← Finset.add_sum_erase S (fun y => term x y) hv, hswap x v]
    rw [← Finset.add_sum_erase (S.erase v) (fun y => term x y) hx, hself x, zero_add]
  rw [hv_row, Finset.sum_congr rfl hrest_rows, Finset.sum_add_distrib]
  ring

lemma exists_pos_smul_of_det_eq_zero {a b : ℝ} {X Y : P}
    (hdet : X 0 * Y 1 = X 1 * Y 0)
    (hX : linForm a b X < 0) (hY : linForm a b Y < 0) :
    ∃ α : ℝ, 0 < α ∧ Y = α • X := by
  have hXsq : 0 < X 0 ^ 2 + X 1 ^ 2 := by
    by_contra hle
    have hx0 : X 0 = 0 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
    have hx1 : X 1 = 0 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
    unfold linForm at hX
    simp [hx0, hx1] at hX
  let α : ℝ := (X 0 * Y 0 + X 1 * Y 1) / (X 0 ^ 2 + X 1 ^ 2)
  have hYX : Y = α • X := by
    ext i
    fin_cases i
    · change Y 0 = (α • X) 0
      simp only [PiLp.smul_apply, smul_eq_mul, α]
      field_simp
      linear_combination -X 1 * hdet
    · change Y 1 = (α • X) 1
      simp only [PiLp.smul_apply, smul_eq_mul, α]
      field_simp
      linear_combination X 0 * hdet
  have hlin : linForm a b Y = α * linForm a b X := by
    rw [hYX]; unfold linForm; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  exact ⟨α, by nlinarith, hYX⟩

lemma neg_count_le_of_flip {S : Finset P} {v u : P} {a b t : ℝ}
    (hsep : ∀ w ∈ S.erase v, linForm a b (w - v) < 0)
    (hu : 0 < linForm a b u)
    (hne_u : ∀ w ∈ S.erase v, side v (v + u) w ≠ 0)
    (hpos_u : ((S.erase v).filter (fun w => 0 < side v (v + u) w)).card ≤ S.card / 2)
    (hneg_u : ((S.erase v).filter (fun w => side v (v + u) w < 0)).card ≤ S.card / 2)
    (ht : 0 < t)
    {x y : P} (hx : x ∈ S.erase v) (hy : y ∈ S.erase v) (hxy : x ≠ y)
    (hv_pos : 0 < side x y v) (hv'_neg : side x y (v + t • u) < 0) :
    ((S.erase v).filter (fun r => side x y r < 0)).card + 2 ≤ S.card / 2 := by
  let R := S.erase v
  let v' := v + t • u
  let hv0 := side x y v
  let hv1 := side x y v'
  have hdiff_pos : 0 < hv0 - hv1 := by dsimp [hv0, hv1, v']; linarith
  let θ : ℝ := hv0 / (hv0 - hv1)
  have hθ_pos : 0 < θ := div_pos hv_pos hdiff_pos
  have hθ_lt1 : θ < 1 := (div_lt_one hdiff_pos).mpr (by dsimp [hv0, hv1, v']; linarith)
  let s₀ : ℝ := θ * t
  have hs₀_pos : 0 < s₀ := mul_pos hθ_pos ht
  have hs₀_lt_t : s₀ < t := by nlinarith
  let z : P := v + s₀ • u
  have hz_coord : ∀ i : Fin 2, z i = (1 - θ) * v i + θ * v' i := by
    intro i; simp only [z, v', s₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hxyz : side x y z = 0 := by
    have hlin : side x y z = (1 - θ) * hv0 + θ * hv1 := by
      dsimp only [hv0, hv1]; unfold side; rw [hz_coord 0, hz_coord 1]; ring
    rw [hlin]; simp only [θ]; field_simp; ring
  have hsep_z : ∀ w ∈ R, linForm a b (w - z) < 0 := by
    intro w hw
    have heq : linForm a b (w - z) = linForm a b (w - v) - s₀ * linForm a b u := by
      unfold linForm z
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]; nlinarith [hsep w hw]
  have hdet_xy : (x - z) 0 * (y - z) 1 = (x - z) 1 * (y - z) 0 := by
    simp only [PiLp.sub_apply]; unfold side at hxyz; linarith
  obtain ⟨α, hα_pos, hyz⟩ := exists_pos_smul_of_det_eq_zero hdet_xy (hsep_z x hx) (hsep_z y hy)
  have hy_eq : y = z + α • (x - z) := by rw [← hyz]; abel
  have hα1 : α ≠ 1 := by
    rintro rfl; apply hxy; rw [hy_eq, one_smul]; abel
  let L : P → ℝ := fun w => side v (v + u) w
  have hL_z : ∀ w : P, L w = side z (z + u) w := by
    intro w; unfold L side z
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hside_xy : ∀ w : P, side x y w = (α - 1) * side z x w := by
    intro w; rw [hy_eq]; unfold side
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hv'_z : v' = z + (t - s₀) • u := by
    ext i; simp only [v', z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hv'_eq : side x y v' = -(α - 1) * (t - s₀) * L x := by
    rw [hside_xy v', hL_z x, hv'_z]
    unfold side; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hαLx : 0 < (α - 1) * L x := by
    have hneg : -(α - 1) * (t - s₀) * L x < 0 := by rw [← hv'_eq]; exact hv'_neg
    nlinarith
  have hLy : L y = α * L x := by
    rw [hL_z y, hL_z x, hy_eq]
    unfold side; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hLr_same : ∀ r ∈ R, side x y r < 0 → 0 < L x * L r := by
    intro r hr hr_neg
    rw [hside_xy r] at hr_neg
    have hsq : 0 < (α - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hα1)
    have hLr_det : L x * side z x r < 0 := by nlinarith
    have hid3 : linForm a b (x - z) * L r =
        linForm a b (r - z) * L x + linForm a b u * side z x r := by
      rw [hL_z r, hL_z x]
      unfold linForm side
      simp only [PiLp.sub_apply, PiLp.add_apply]; ring
    have hLx_sq : 0 < L x ^ 2 := sq_pos_of_ne_zero (hne_u x hx)
    have hmul : linForm a b (x - z) * (L x * L r) =
        linForm a b (r - z) * L x ^ 2 + linForm a b u * (L x * side z x r) := by
      linear_combination L x * hid3
    nlinarith [hsep_z x hx, hsep_z r hr]
  let F := R.filter (fun r => side x y r < 0)
  have hx_notF : x ∉ F := by simp [F, side_self_mid]
  have hy_notF : y ∉ F := by simp [F, side_self_right]
  have hx_not_ins : x ∉ insert y F := by simp [hxy, hx_notF]
  have hcard_ins : (insert x (insert y F)).card = F.card + 2 := by
    rw [Finset.card_insert_of_notMem hx_not_ins, Finset.card_insert_of_notMem hy_notF]
  rcases lt_or_gt_of_ne (hne_u x hx) with hLx_neg | hLx_pos
  · have hsub : insert x (insert y F) ⊆ R.filter (fun w => L w < 0) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_filter, F] at hw ⊢
      rcases hw with rfl | rfl | ⟨hwR, hw_neg⟩
      · exact ⟨hx, hLx_neg⟩
      · exact ⟨hy, by nlinarith⟩
      · exact ⟨hwR, by nlinarith [hLr_same w hwR hw_neg]⟩
    have hle := Finset.card_le_card hsub
    rw [hcard_ins] at hle
    exact hle.trans hneg_u
  · have hsub : insert x (insert y F) ⊆ R.filter (fun w => 0 < L w) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_filter, F] at hw ⊢
      rcases hw with rfl | rfl | ⟨hwR, hw_neg⟩
      · exact ⟨hx, hLx_pos⟩
      · exact ⟨hy, by nlinarith⟩
      · exact ⟨hwR, by nlinarith [hLr_same w hwR hw_neg]⟩
    have hle := Finset.card_le_card hsub
    rw [hcard_ins] at hle
    exact hle.trans hpos_u

lemma score_le_of_halving_jump {S : Finset P} (hS : GeneralPosition S) (hS4 : 4 ≤ S.card)
    {v u : P} (hv : v ∈ S) {a b t : ℝ}
    (hsep : ∀ w ∈ S.erase v, linForm a b (w - v) < 0)
    (hu : 0 < linForm a b u)
    (hne_u : ∀ w ∈ S.erase v, side v (v + u) w ≠ 0)
    (hpos_u : ((S.erase v).filter (fun w => 0 < side v (v + u) w)).card ≤ S.card / 2)
    (hneg_u : ((S.erase v).filter (fun w => side v (v + u) w < 0)).card ≤ S.card / 2)
    (ht : 0 < t)
    (hS' : GeneralPosition (insert (v + t • u) (S.erase v))) :
    score S ≤ score (insert (v + t • u) (S.erase v)) ∧
      (score S = score (insert (v + t • u) (S.erase v)) →
        ∀ x ∈ S.erase v, ∀ y ∈ (S.erase v).erase x,
          0 < side x y v * side x y (v + t • u)) := by
  let R := S.erase v
  let v' := v + t • u
  let S' := insert v' R
  have hv'_notR : v' ∉ R := by
    intro hmem
    have hneg := hsep v' hmem
    have hpos : 0 < linForm a b (v' - v) := by
      have heq : linForm a b (v' - v) = t * linForm a b u := by
        unfold linForm v'; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [heq]; exact mul_pos ht hu
    linarith
  have hv'_mem : v' ∈ S' := Finset.mem_insert_self v' R
  have hS'_erase : S'.erase v' = R := Finset.erase_insert hv'_notR
  have hsep' : ∀ w ∈ S'.erase v', linForm a b (w - v') < 0 := by
    rw [hS'_erase]
    intro w hw
    have heq : linForm a b (w - v') = linForm a b (w - v) - t * linForm a b u := by
      unfold linForm v'
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq]; nlinarith [hsep w hw]
  have hv_notR : v ∉ R := Finset.notMem_erase v S
  have hS_eq : S = insert v R := (Finset.insert_erase hv).symm
  have hvert_eq : (∑ x ∈ S.erase v,
      (S.filter (fun r => 0 < side v x r)).card *
        (S.filter (fun r => side v x r < 0)).card) =
    (∑ x ∈ S'.erase v',
      (S'.filter (fun r => 0 < side v' x r)).card *
        (S'.filter (fun r => side v' x r < 0)).card) := by
    rw [sum_vertex_eq_of_sep hS hv hsep, sum_vertex_eq_of_sep hS' hv'_mem hsep', hS'_erase]
  let term : Finset P → P → P → ℕ := fun A x y =>
    (A.filter (fun r => 0 < side x y r)).card *
      (A.filter (fun r => side x y r < 0)).card
  have hterm_swap : ∀ (A : Finset P) (x y : P), term A y x = term A x y := by
    intro A x y
    have h1 : A.filter (fun r => 0 < side y x r) = A.filter (fun r => side x y r < 0) := by
      ext r; simp only [Finset.mem_filter]; rw [side_swap12]
      constructor <;> rintro ⟨hr, h⟩ <;> exact ⟨hr, by linarith⟩
    have h2 : A.filter (fun r => side y x r < 0) = A.filter (fun r => 0 < side x y r) := by
      ext r; simp only [Finset.mem_filter]; rw [side_swap12]
      constructor <;> rintro ⟨hr, h⟩ <;> exact ⟨hr, by linarith⟩
    simp only [term, h1, h2, mul_comm]
  have hflip_lt : ∀ {x y : P}, x ∈ R → y ∈ R → x ≠ y →
      0 < side x y v → side x y v' < 0 → term S x y < term S' x y := by
    intro x y hx hy hxy hv_pos hv'_neg
    let P₀ := (R.filter (fun r => 0 < side x y r)).card
    let N₀ := (R.filter (fun r => side x y r < 0)).card
    have hS_pos : (S.filter (fun r => 0 < side x y r)).card = P₀ + 1 := by
      rw [hS_eq, Finset.filter_insert, if_pos hv_pos,
        Finset.card_insert_of_notMem (by simp [hv_notR])]
    have hS_neg : (S.filter (fun r => side x y r < 0)).card = N₀ := by
      rw [hS_eq, Finset.filter_insert, if_neg (by linarith)]
    have hS'_pos : (S'.filter (fun r => 0 < side x y r)).card = P₀ := by
      rw [Finset.filter_insert, if_neg (by linarith)]
    have hS'_neg : (S'.filter (fun r => side x y r < 0)).card = N₀ + 1 := by
      rw [Finset.filter_insert, if_pos hv'_neg,
        Finset.card_insert_of_notMem (by simp [hv'_notR])]
    have hPN_sum : P₀ + N₀ = S.card - 3 := by
      have htot := card_pos_neg_line hS (Finset.mem_of_mem_erase hx)
        (Finset.mem_of_mem_erase hy) hxy
      rw [hS_pos, hS_neg] at htot
      omega
    have hN_bound : N₀ + 2 ≤ S.card / 2 :=
      neg_count_le_of_flip hsep hu hne_u hpos_u hneg_u ht hx hy hxy hv_pos hv'_neg
    dsimp [term]
    rw [hS_pos, hS_neg, hS'_pos, hS'_neg]
    have hNP : N₀ < P₀ := by omega
    nlinarith
  have hpair : ∀ x ∈ R, ∀ y ∈ R.erase x,
      term S x y ≤ term S' x y ∧
        (side x y v * side x y v' ≤ 0 → term S x y < term S' x y) := by
    intro x hx y hy_er
    have hy : y ∈ R := Finset.mem_of_mem_erase hy_er
    have hxy : x ≠ y := (Finset.mem_erase.mp hy_er).1.symm
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    have hyv : y ≠ v := Finset.ne_of_mem_erase hy
    have hxv' : x ≠ v' := fun h => hv'_notR (h ▸ hx)
    have hyv' : y ≠ v' := fun h => hv'_notR (h ▸ hy)
    have hne_v := side_ne_zero_of_genPos hS
      (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hv hxy hxv hyv
    have hne_v' := side_ne_zero_of_genPos hS'
      (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hv'_mem hxy hxv' hyv'
    rcases lt_or_gt_of_ne hne_v with hv_lt | hv_gt <;>
      rcases lt_or_gt_of_ne hne_v' with hv'_lt | hv'_gt
    · have heq : term S x y = term S' x y := by
        dsimp [term]
        rw [hS_eq, Finset.filter_insert, if_neg (by linarith),
          Finset.filter_insert, if_pos hv_lt, Finset.card_insert_of_notMem (by simp [hv_notR]),
          Finset.filter_insert, if_neg (by linarith),
          Finset.filter_insert, if_pos hv'_lt, Finset.card_insert_of_notMem (by simp [hv'_notR])]
      exact ⟨heq.le, fun hle => absurd (mul_pos_of_neg_of_neg hv_lt hv'_lt) (not_lt.mpr hle)⟩
    · have hv_yx : 0 < side y x v := by rw [side_swap12]; linarith
      have hv'_yx : side y x v' < 0 := by rw [side_swap12]; linarith
      have hlt := hflip_lt hy hx hxy.symm hv_yx hv'_yx
      have hlt' : term S x y < term S' x y := by
        linarith [hterm_swap S y x, hterm_swap S' y x]
      exact ⟨hlt'.le, fun _ => hlt'⟩
    · have hlt := hflip_lt hx hy hxy hv_gt hv'_lt
      exact ⟨hlt.le, fun _ => hlt⟩
    · have heq : term S x y = term S' x y := by
        dsimp [term]
        rw [hS_eq, Finset.filter_insert, if_pos hv_gt,
          Finset.card_insert_of_notMem (by simp [hv_notR]),
          Finset.filter_insert, if_neg (by linarith),
          Finset.filter_insert, if_pos hv'_gt,
          Finset.card_insert_of_notMem (by simp [hv'_notR]),
          Finset.filter_insert, if_neg (by linarith)]
      exact ⟨heq.le, fun hle => absurd (mul_pos hv_gt hv'_gt) (not_lt.mpr hle)⟩
  have hsp_S := score_split_vertex hv
  have hsp_S' := score_split_vertex hv'_mem
  rw [hvert_eq, hS'_erase] at hsp_S
  rw [hS'_erase] at hsp_S'
  have hsum_le : (∑ x ∈ R, ∑ y ∈ R.erase x, term S x y) ≤
      ∑ x ∈ R, ∑ y ∈ R.erase x, term S' x y :=
    Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => (hpair x hx y hy).1
  dsimp only [R, S', v', term] at hsp_S hsp_S' hsum_le ⊢
  refine ⟨by omega, fun hscore_eq x hx y hy => ?_⟩
  by_contra hnot_pos
  have hlt_xy : term S x y < term S' x y := (hpair x hx y hy).2 (le_of_not_gt hnot_pos)
  have hinner_lt : (∑ z ∈ R.erase x, term S x z) < ∑ z ∈ R.erase x, term S' x z :=
    Finset.sum_lt_sum (fun z hz => (hpair x hx z hz).1) ⟨y, hy, hlt_xy⟩
  have houter_lt : (∑ w ∈ R, ∑ z ∈ R.erase w, term S w z) <
      ∑ w ∈ R, ∑ z ∈ R.erase w, term S' w z :=
    Finset.sum_lt_sum (fun w hw => Finset.sum_le_sum fun z hz => (hpair w hw z hz).1)
      ⟨x, hx, hinner_lt⟩
  dsimp only [R, S', v', term] at houter_lt
  omega

lemma exists_halving_ray {S : Finset P} (hS : GeneralPosition S) (hS4 : 4 ≤ S.card)
    {v q₀ : P} (hv : v ∈ S) (hq₀ : q₀ ∈ S.erase v)
    {a b s : ℝ} (hsep : ∀ x ∈ S.erase v, linForm a b (x - v) < 0)
    (hs : s = 1 ∨ s = -1)
    (hhalf : (S.card - 1) / 2 ≤ ((S.erase v).filter (fun z => 0 < s * side v q₀ z)).card) :
    ∃ (u a₁ a₂ : P) (w₁ w₂ : ℝ) (K : Finset P),
      a₁ ∈ K ∧ a₂ ∈ S.erase v ∧ a₁ ≠ a₂ ∧
      0 < w₁ ∧ 0 < w₂ ∧
      u = -(w₂ • (a₁ - v) + w₁ • (a₂ - v)) ∧
      0 < linForm a b u ∧
      (∀ x ∈ S.erase v, side v (v + u) x ≠ 0) ∧
      ((S.erase v).filter (fun x => 0 < side v (v + u) x)).card ≤ S.card / 2 ∧
      ((S.erase v).filter (fun x => side v (v + u) x < 0)).card ≤ S.card / 2 ∧
      K = (S.erase v).filter (fun x => s * side v (v + u) x < 0) ∧
      K.card = (S.card - 1) / 2 ∧
      K ⊆ (S.erase v).filter (fun z => 0 < s * side v q₀ z) ∧
      0 < -s * side v q₀ (v + u) := by
  let T := S.erase v
  have hT_card : T.card = S.card - 1 := Finset.card_erase_of_mem hv
  let σ : P → ℝ := fun x => -s * raySlope a b v x
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hσ_lt_iff : ∀ {x y : P}, linForm a b (x - v) < 0 → linForm a b (y - v) < 0 →
      (σ x < σ y ↔ 0 < s * side v y x) := by
    intro x y hx hy
    dsimp [σ]
    rcases hs with rfl | rfl
    · simp only [neg_one_mul, one_mul, neg_lt_neg_iff]
      exact (side_pos_iff_raySlope_lt hy hx).symm
    · simp only [neg_neg, one_mul, neg_one_mul]
      rw [side_swap23 v x y, neg_neg]
      exact (side_pos_iff_raySlope_lt hx hy).symm
  have hσ_inj : ∀ x ∈ T, ∀ y ∈ T, σ x = σ y → x = y := by
    intro x hx y hy heq
    apply raySlope_injOn hS hv hsep x hx y hy
    dsimp [σ] at heq
    rcases hs with rfl | rfl <;> linarith
  let rk := finsetRank T σ
  have himg := image_finsetRank_eq_range hσ_inj
  let k := (S.card - 1) / 2
  have hk_pos : 1 ≤ k := by omega
  have hk_lt : k < T.card := by omega
  have hk1_mem : k - 1 ∈ T.image rk := by rw [himg, Finset.mem_range]; omega
  have hk_mem : k ∈ T.image rk := by rw [himg, Finset.mem_range]; omega
  obtain ⟨a₁, ha₁T, hrk_a₁⟩ := Finset.mem_image.mp hk1_mem
  obtain ⟨a₂, ha₂T, hrk_a₂⟩ := Finset.mem_image.mp hk_mem
  have ha₁a₂_lt : σ a₁ < σ a₂ :=
    (finsetRank_lt_iff hσ_inj ha₁T ha₂T).mp (by dsimp only [rk] at hrk_a₁ hrk_a₂; omega)
  have ha₁_ne_a₂ : a₁ ≠ a₂ := fun h => by subst h; exact lt_irrefl _ ha₁a₂_lt
  have hrk_q₀_eq : rk q₀ = (T.filter (fun z => 0 < s * side v q₀ z)).card := by
    dsimp [rk, finsetRank]
    congr 1; ext z; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hσ_lt_iff (hsep z hz) (hsep q₀ hq₀)).mp h⟩,
      fun ⟨hz, h⟩ => ⟨hz, (hσ_lt_iff (hsep z hz) (hsep q₀ hq₀)).mpr h⟩⟩
  have hk_le_q₀ : k ≤ rk q₀ := by rw [hrk_q₀_eq]; exact hhalf
  have hσ_a₁_q₀ : σ a₁ < σ q₀ :=
    (finsetRank_lt_iff hσ_inj ha₁T hq₀).mp (by dsimp only [rk] at hrk_a₁ hk_le_q₀; omega)
  have hside_q₀_a₁ : 0 < s * side v q₀ a₁ :=
    (hσ_lt_iff (hsep a₁ ha₁T) (hsep q₀ hq₀)).mp hσ_a₁_q₀
  have hside_q₀_a₂ : 0 ≤ s * side v q₀ a₂ := by
    rcases eq_or_lt_of_le (show rk a₂ ≤ rk q₀ by omega) with heq | hlt
    · have h := finsetRank_injOn hσ_inj a₂ ha₂T q₀ hq₀ heq
      subst h; simp [side_self_right]
    · exact le_of_lt ((hσ_lt_iff (hsep a₂ ha₂T) (hsep q₀ hq₀)).mp
        ((finsetRank_lt_iff hσ_inj ha₂T hq₀).mp hlt))
  let w₁ : ℝ := -linForm a b (a₁ - v)
  let w₂ : ℝ := -linForm a b (a₂ - v)
  have hw₁_pos : 0 < w₁ := neg_pos.mpr (hsep a₁ ha₁T)
  have hw₂_pos : 0 < w₂ := neg_pos.mpr (hsep a₂ ha₂T)
  let tail : P := w₂ • (a₁ - v) + w₁ • (a₂ - v)
  let u : P := -tail
  have hu_pos : 0 < linForm a b u := by
    have heq : linForm a b u = 2 * w₁ * w₂ := by
      dsimp [u, tail, w₁, w₂]; unfold linForm
      simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [heq]; positivity
  have htail_sep : linForm a b ((v + tail) - v) < 0 := by
    have heq : linForm a b ((v + tail) - v) = -linForm a b u := by
      dsimp [u]; unfold linForm
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply]; ring
    rw [heq]; linarith
  have hσ_tail : σ (v + tail) = (σ a₁ + σ a₂) / 2 := by
    dsimp [σ, raySlope]
    have hlin_t : -linForm a b ((v + tail) - v) = 2 * w₁ * w₂ := by
      dsimp [tail, w₁, w₂]; unfold linForm
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have horth_t : orthForm a b ((v + tail) - v) =
        w₂ * orthForm a b (a₁ - v) + w₁ * orthForm a b (a₂ - v) := by
      dsimp [tail]; unfold orthForm
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hlin_t, horth_t]
    dsimp [w₁, w₂]
    have hne1 : linForm a b (a₁ - v) ≠ 0 := ne_of_lt (hsep a₁ ha₁T)
    have hne2 : linForm a b (a₂ - v) ≠ 0 := ne_of_lt (hsep a₂ ha₂T)
    field_simp
    ring
  have hside_u_tail : ∀ x : P, side v (v + u) x = -side v (v + tail) x := by
    intro x; dsimp [u]; unfold side
    simp only [PiLp.add_apply, PiLp.neg_apply]; ring
  have hK_iff : ∀ x ∈ T, (s * side v (v + u) x < 0 ↔ rk x < k) ∧
      (0 < s * side v (v + u) x ↔ k ≤ rk x) := by
    intro x hx
    have h1 : s * side v (v + u) x < 0 ↔ σ x < σ (v + tail) := by
      rw [hside_u_tail x]
      have : s * -side v (v + tail) x < 0 ↔ 0 < s * side v (v + tail) x := by
        constructor <;> intro h <;> linarith
      rw [this, ← hσ_lt_iff (hsep x hx) htail_sep]
    have h2 : 0 < s * side v (v + u) x ↔ σ (v + tail) < σ x := by
      rw [hside_u_tail x]
      have : 0 < s * -side v (v + tail) x ↔ 0 < s * side v x (v + tail) := by
        rw [side_swap23 v x (v + tail)]; constructor <;> intro h <;> linarith
      rw [this, ← hσ_lt_iff htail_sep (hsep x hx)]
    rw [h1, h2, hσ_tail]
    have hle_a₁ : rk x < k ↔ σ x ≤ σ a₁ := by
      have : rk x < k ↔ rk x ≤ rk a₁ := by omega
      rw [this]
      constructor
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [finsetRank_injOn hσ_inj x hx a₁ ha₁T heq]
        · exact le_of_lt ((finsetRank_lt_iff hσ_inj hx ha₁T).mp hlt)
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [hσ_inj x hx a₁ ha₁T heq]
        · exact le_of_lt ((finsetRank_lt_iff hσ_inj hx ha₁T).mpr hlt)
    have hge_a₂ : k ≤ rk x ↔ σ a₂ ≤ σ x := by
      have : k ≤ rk x ↔ rk a₂ ≤ rk x := by omega
      rw [this]
      constructor
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [finsetRank_injOn hσ_inj a₂ ha₂T x hx heq]
        · exact le_of_lt ((finsetRank_lt_iff hσ_inj ha₂T hx).mp hlt)
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [hσ_inj a₂ ha₂T x hx heq]
        · exact le_of_lt ((finsetRank_lt_iff hσ_inj ha₂T hx).mpr hlt)
    have hpart : rk x < k ∨ k ≤ rk x := lt_or_ge (rk x) k
    constructor
    · refine ⟨fun hlt => ?_, fun hrk => by linarith [hle_a₁.mp hrk]⟩
      rcases hpart with hrk | hrk
      · exact hrk
      · linarith [hge_a₂.mp hrk]
    · refine ⟨fun hgt => ?_, fun hrk => by linarith [hge_a₂.mp hrk]⟩
      rcases hpart with hrk | hrk
      · linarith [hle_a₁.mp hrk]
      · exact hrk
  have hne_u : ∀ x ∈ T, side v (v + u) x ≠ 0 := by
    intro x hx h0
    rcases lt_or_ge (rk x) k with hrk | hrk
    · have := (hK_iff x hx).1.mpr hrk; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    · have := (hK_iff x hx).2.mpr hrk; rw [h0, mul_zero] at this; exact lt_irrefl _ this
  let K := T.filter (fun x => s * side v (v + u) x < 0)
  let K' := T.filter (fun x => 0 < s * side v (v + u) x)
  have hK_eq_rk : K = T.filter (fun x => rk x < k) := by
    ext x; simp only [K, Finset.mem_filter]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, (hK_iff x hx).1.mp h⟩,
      fun ⟨hx, h⟩ => ⟨hx, (hK_iff x hx).1.mpr h⟩⟩
  have hK'_eq_rk : K' = T.filter (fun x => k ≤ rk x) := by
    ext x; simp only [K', Finset.mem_filter]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, (hK_iff x hx).2.mp h⟩,
      fun ⟨hx, h⟩ => ⟨hx, (hK_iff x hx).2.mpr h⟩⟩
  have hK_card : K.card = k := by
    rw [hK_eq_rk]
    have hinj_rk : Set.InjOn rk (T.filter (fun x => rk x < k)) :=
      fun x hx y hy h => finsetRank_injOn hσ_inj x (Finset.mem_filter.mp hx).1
        y (Finset.mem_filter.mp hy).1 h
    rw [← Finset.card_image_of_injOn hinj_rk]
    have himg_k : (T.filter (fun x => rk x < k)).image rk = Finset.range k := by
      ext j; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨x, ⟨_, hlt⟩, rfl⟩; exact hlt
      · intro hj
        have hj_mem : j ∈ T.image rk := by rw [himg, Finset.mem_range]; omega
        obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hj_mem
        exact ⟨x, ⟨hxT, hj⟩, rfl⟩
    rw [himg_k, Finset.card_range]
  have hK'_card : K'.card = T.card - k := by
    rw [hK'_eq_rk]
    have hdisj : Disjoint (T.filter (fun x => rk x < k)) (T.filter (fun x => k ≤ rk x)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : T.filter (fun x => rk x < k) ∪ T.filter (fun x => k ≤ rk x) = T := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun hx => (lt_or_ge (rk x) k).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, ← hK_eq_rk, hK_card] at htot
    omega
  have hpos_le : (T.filter (fun x => 0 < side v (v + u) x)).card ≤ S.card / 2 := by
    rcases hs with rfl | rfl
    · have : T.filter (fun x => 0 < side v (v + u) x) = K' := by
        ext x; simp [K']
      rw [this, hK'_card, hT_card]; omega
    · have : T.filter (fun x => 0 < side v (v + u) x) = K := by
        ext x; simp only [K, Finset.mem_filter, neg_one_mul, neg_lt_zero]
      rw [this, hK_card]; omega
  have hneg_le : (T.filter (fun x => side v (v + u) x < 0)).card ≤ S.card / 2 := by
    rcases hs with rfl | rfl
    · have : T.filter (fun x => side v (v + u) x < 0) = K := by
        ext x; simp [K]
      rw [this, hK_card]; omega
    · have : T.filter (fun x => side v (v + u) x < 0) = K' := by
        ext x; simp only [K', Finset.mem_filter, neg_one_mul, Left.neg_pos_iff]
      rw [this, hK'_card, hT_card]; omega
  have ha₁K : a₁ ∈ K := by
    rw [hK_eq_rk, Finset.mem_filter]
    exact ⟨ha₁T, by omega⟩
  have hK_sub : K ⊆ T.filter (fun z => 0 < s * side v q₀ z) := by
    rw [hK_eq_rk]
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, (hσ_lt_iff (hsep z hz.1) (hsep q₀ hq₀)).mp ?_⟩
    exact (finsetRank_lt_iff hσ_inj hz.1 hq₀).mp (lt_of_lt_of_le hz.2 hk_le_q₀)
  have hcq_pos : 0 < -s * side v q₀ (v + u) := by
    have heq : -s * side v q₀ (v + u) =
        w₂ * (s * side v q₀ a₁) + w₁ * (s * side v q₀ a₂) := by
      dsimp [u, tail]; unfold side
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [heq]
    nlinarith
  exact ⟨u, a₁, a₂, w₁, w₂, K, ha₁K, ha₂T, ha₁_ne_a₂, hw₁_pos, hw₂_pos, rfl,
    hu_pos, hne_u, hpos_le, hneg_le, rfl, hK_card, hK_sub, hcq_pos⟩

/-! ### Part 4: Two-Ray Divergence, Generic Jump Parameter, and Main Theorem -/

lemma eq_smul_of_det_eq_zero {D W : P} (hD : D ≠ 0) (hdet : D 0 * W 1 = D 1 * W 0) :
    ∃ c : ℝ, W = c • D := by
  have hDsq : 0 < D 0 ^ 2 + D 1 ^ 2 := by
    by_contra hle
    have h0 : D 0 = 0 := by nlinarith [sq_nonneg (D 0), sq_nonneg (D 1)]
    have h1 : D 1 = 0 := by nlinarith [sq_nonneg (D 0), sq_nonneg (D 1)]
    apply hD
    ext i
    fin_cases i <;> simp [h0, h1]
  let c : ℝ := (D 0 * W 0 + D 1 * W 1) / (D 0 ^ 2 + D 1 ^ 2)
  refine ⟨c, ?_⟩
  ext i
  fin_cases i
  · change W 0 = (c • D) 0
    simp only [PiLp.smul_apply, smul_eq_mul, c]; field_simp; linear_combination -D 1 * hdet
  · change W 1 = (c • D) 1
    simp only [PiLp.smul_apply, smul_eq_mul, c]; field_simp; linear_combination D 0 * hdet

lemma smul_right_inj_of_ne_zero {D : P} (hD : D ≠ 0) {c₁ c₂ : ℝ} (h : c₁ • D = c₂ • D) :
    c₁ = c₂ := by
  by_cases h0 : D 0 = 0
  · have h1 : D 1 ≠ 0 := by
      intro h1; apply hD; ext i; fin_cases i <;> simp [h0, h1]
    have hi := congr_arg (fun x : P => x 1) h
    simp only [PiLp.smul_apply, smul_eq_mul] at hi
    exact mul_right_cancel₀ h1 hi
  · have hi := congr_arg (fun x : P => x 0) h
    simp only [PiLp.smul_apply, smul_eq_mul] at hi
    exact mul_right_cancel₀ h0 hi

lemma ray_divergence {p q zstar u_p u_q : P} (hpq : p ≠ q)
    (hc_p : 0 < -side p q (p + u_p))
    (hc_q : 0 < -side p q (q + u_q))
    (hz_pos : 0 < side p q zstar)
    (hz_p : side p (p + u_p) zstar < 0)
    (hz_q : 0 < side q (q + u_q) zstar) :
    ∃ m : ℝ, 0 < m ∧ ∀ y : ℝ,
      (q + (y / (-side p q (q + u_q))) • u_q) -
        (p + (y / (-side p q (p + u_p))) • u_p) = (1 + m * y) • (q - p) := by
  let c_p := -side p q (p + u_p)
  let c_q := -side p q (q + u_q)
  have hcp_ne : c_p ≠ 0 := ne_of_gt hc_p
  have hcq_ne : c_q ≠ 0 := ne_of_gt hc_q
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hdet_up : (q 0 - p 0) * u_p 1 - (q 1 - p 1) * u_p 0 = -c_p := by
    dsimp [c_p]; unfold side; simp only [PiLp.add_apply]; ring
  have hdet_uq : (q 0 - p 0) * u_q 1 - (q 1 - p 1) * u_q 0 = -c_q := by
    dsimp [c_q]; unfold side; simp only [PiLp.add_apply]; ring
  let vdiff : P := (1 / c_q) • u_q - (1 / c_p) • u_p
  have hdet_vd : (q - p) 0 * vdiff 1 = (q - p) 1 * vdiff 0 := by
    simp only [vdiff, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination c_p * hdet_uq - c_q * hdet_up
  obtain ⟨m, hvdiff⟩ := eq_smul_of_det_eq_zero hqp hdet_vd
  let xp : ℝ → P := fun y => p + (y / c_p) • u_p
  let xq : ℝ → P := fun y => q + (y / c_q) • u_q
  have hdiff_eq : ∀ y : ℝ, xq y - xp y = (1 + m * y) • (q - p) := by
    intro y
    have hstep : xq y - xp y = (q - p) + y • vdiff := by
      ext i
      simp only [xq, xp, vdiff, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; ring
    rw [hstep, hvdiff, smul_smul, mul_comm y m, add_smul, one_smul]
  let S₀ : ℝ := side p q zstar
  let W₁ : P := zstar - xp (-S₀)
  have hdet_W₁ : (q - p) 0 * W₁ 1 = (q - p) 1 * W₁ 0 := by
    have hS₀ : (q 0 - p 0) * (zstar 1 - p 1) - (q 1 - p 1) * (zstar 0 - p 0) = S₀ := rfl
    simp only [W₁, xp, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination c_p * hS₀ + S₀ * hdet_up
  obtain ⟨α, hW₁⟩ := eq_smul_of_det_eq_zero hqp hdet_W₁
  have hz_eq₁ : zstar = xp (-S₀) + α • (q - p) := by
    rw [← hW₁]; dsimp [W₁]; abel
  have hLp_z : side p (p + u_p) zstar = α * c_p := by
    rw [hz_eq₁]; dsimp [xp, c_p]; unfold side
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hα_neg : α < 0 := by nlinarith
  let W₂ : P := xq (-S₀) - zstar
  have hdet_W₂ : (q - p) 0 * W₂ 1 = (q - p) 1 * W₂ 0 := by
    have hS₀ : (q 0 - p 0) * (zstar 1 - p 1) - (q 1 - p 1) * (zstar 0 - p 0) = S₀ := rfl
    simp only [W₂, xq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -c_q * hS₀ - S₀ * hdet_uq
  obtain ⟨β, hW₂⟩ := eq_smul_of_det_eq_zero hqp hdet_W₂
  have hz_eq₂ : zstar = xq (-S₀) - β • (q - p) := by
    rw [← hW₂]; dsimp [W₂]; abel
  have hLq_z : side q (q + u_q) zstar = -β * c_q := by
    rw [hz_eq₂]; dsimp [xq, c_q]; unfold side
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hβ_neg : β < 0 := by nlinarith
  have hsum_W : xq (-S₀) - xp (-S₀) = (α + β) • (q - p) := by
    have h12 : xq (-S₀) - xp (-S₀) = W₁ + W₂ := by dsimp [W₁, W₂]; abel
    rw [h12, hW₁, hW₂, ← add_smul]
  have hlam_eq : 1 + m * (-S₀) = α + β :=
    smul_right_inj_of_ne_zero hqp ((hdiff_eq (-S₀)).symm.trans hsum_W)
  exact ⟨m, by nlinarith [hz_pos], hdiff_eq⟩

lemma finset_apply_coord (S : Finset P) (w : P → ℝ) (i : Fin 2) :
    (∑ x ∈ S, w x • x) i = ∑ x ∈ S, w x * x i := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]

lemma sum_mul_side_eq_zero {S : Finset P} {w : P → ℝ} {q : P}
    (hsum : ∑ x ∈ S, w x = 1) (hcm : ∑ x ∈ S, w x • x = q) (u : P) :
    (∑ x ∈ S, w x * side q u x = 0) ∧ (∑ x ∈ S, w x * side q x u = 0) := by
  have h0 : ∑ x ∈ S, w x * x 0 = q 0 := by rw [← finset_apply_coord, hcm]
  have h1 : ∑ x ∈ S, w x * x 1 = q 1 := by rw [← finset_apply_coord, hcm]
  have hid1 : ∑ x ∈ S, w x * side q u x =
      (u 0 - q 0) * (∑ x ∈ S, w x * x 1) - (u 1 - q 1) * (∑ x ∈ S, w x * x 0) -
        ((u 0 - q 0) * q 1 - (u 1 - q 1) * q 0) * (∑ x ∈ S, w x) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by unfold side; ring
  have hid2 : ∑ x ∈ S, w x * side q x u = -(∑ x ∈ S, w x * side q u x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [side_swap23 q x u]; ring
  rw [hid2, hid1, h0, h1, hsum]
  exact ⟨by ring, by ring⟩

lemma q_extreme_after_p_jump {A : Finset P} (hA : GeneralPosition A)
    {p q r_pos r_neg p' : P}
    (hp : p ∈ A) (hq : q ∈ A) (hr_posA : r_pos ∈ A) (hr_negA : r_neg ∈ A)
    (hr_pos : 0 < side p q r_pos) (hr_neg : side p q r_neg < 0)
    (hq_ext : q ∉ convexHull ℝ ((A.erase q : Finset P) : Set P))
    {aq bq : ℝ} (hsep_q : ∀ x ∈ A.erase q, linForm aq bq (x - q) < 0)
    (hp'_notA : p' ∉ A)
    (hA₁ : GeneralPosition (insert p' (A.erase p)))
    (hsame : ∀ x ∈ A.erase p, ∀ y ∈ (A.erase p).erase x, 0 < side x y p * side x y p') :
    q ∉ convexHull ℝ (((insert p' (A.erase p)).erase q : Finset P) : Set P) := by
  intro hq_hull
  have hp'q : p' ≠ q := fun h => hp'_notA (h ▸ hq)
  have hpq : p ≠ q := by rintro rfl; rw [side_self_left] at hr_pos; linarith
  let R := (A.erase p).erase q
  have herase_eq : (insert p' (A.erase p)).erase q = insert p' R :=
    Finset.erase_insert_of_ne hp'q
  rw [herase_eq, mem_finset_convexHull_iff] at hq_hull
  obtain ⟨w, hw_nonneg, hw_sum, hw_cm⟩ := hq_hull
  have hp'_notR : p' ∉ R := fun h =>
    hp'_notA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hwp'_pos : 0 < w p' := by
    refine lt_of_le_of_ne (hw_nonneg p' (Finset.mem_insert_self p' R)) fun h0 => ?_
    have h0' : w p' = 0 := h0.symm
    have hw_sumR : ∑ z ∈ R, w z = 1 := by
      rw [Finset.sum_insert hp'_notR, h0', zero_add] at hw_sum; exact hw_sum
    have hw_cmR : ∑ z ∈ R, w z • z = q := by
      rw [Finset.sum_insert hp'_notR, h0', zero_smul, zero_add] at hw_cm; exact hw_cm
    have hq_inR : q ∈ convexHull ℝ ((R : Finset P) : Set P) :=
      mem_finset_convexHull_iff.mpr ⟨w, fun z hz => hw_nonneg z (Finset.mem_insert_of_mem hz),
        hw_sumR, hw_cmR⟩
    have hR_sub : ((R : Finset P) : Set P) ⊆ ((A.erase q : Finset P) : Set P) := by
      intro z hz; simp only [Finset.mem_coe, Finset.mem_erase, R] at hz ⊢
      exact ⟨hz.1, hz.2.2⟩
    exact hq_ext (convexHull_mono hR_sub hq_inR)
  have hr_posR : r_pos ∈ R := by
    simp only [R, Finset.mem_erase]
    refine ⟨?_, ?_, hr_posA⟩
    · rintro rfl; rw [side_self_right] at hr_pos; linarith
    · rintro rfl; rw [side_self_mid] at hr_pos; linarith
  have hr_negR : r_neg ∈ R := by
    simp only [R, Finset.mem_erase]
    refine ⟨?_, ?_, hr_negA⟩
    · rintro rfl; rw [side_self_right] at hr_neg; linarith
    · rintro rfl; rw [side_self_mid] at hr_neg; linarith
  have hR_sub_q : ∀ z ∈ R, z ∈ A.erase q := fun z hz => by
    simp only [R, Finset.mem_erase] at hz ⊢
    exact ⟨hz.1, hz.2.2⟩
  let fq := raySlope aq bq q
  have hfq_inj := raySlope_injOn hA hq hsep_q
  obtain ⟨z₁, hz₁R, hz₁_min⟩ := Finset.exists_min_image R fq ⟨r_pos, hr_posR⟩
  obtain ⟨z₂, hz₂R, hz₂_max⟩ := Finset.exists_max_image R fq ⟨r_pos, hr_posR⟩
  have hr_ne : r_pos ≠ r_neg := by rintro rfl; linarith
  have hfq_lt : fq z₁ < fq z₂ := by
    refine lt_of_le_of_ne ((hz₁_min r_pos hr_posR).trans (hz₂_max r_pos hr_posR)) fun heq => ?_
    have hr1 : fq r_pos = fq z₁ := le_antisymm (heq ▸ hz₂_max r_pos hr_posR) (hz₁_min r_pos hr_posR)
    have hr2 : fq r_neg = fq z₁ := le_antisymm (heq ▸ hz₂_max r_neg hr_negR) (hz₁_min r_neg hr_negR)
    exact hr_ne (hfq_inj r_pos (hR_sub_q r_pos hr_posR) r_neg (hR_sub_q r_neg hr_negR)
      (hr1.trans hr2.symm))
  have hz₁z₂_ne : z₁ ≠ z₂ := fun h => by subst h; exact lt_irrefl _ hfq_lt
  have hqz₁z₂_pos : 0 < side q z₁ z₂ :=
    (side_pos_iff_raySlope_lt (hsep_q z₁ (hR_sub_q z₁ hz₁R))
      (hsep_q z₂ (hR_sub_q z₂ hz₂R))).mpr hfq_lt
  have hz₁_nonneg : ∀ z ∈ R, 0 ≤ side q z₁ z := by
    intro z hz
    by_cases hzz₁ : z = z₁
    · subst hzz₁; simp [side_self_right]
    · have hlt : fq z₁ < fq z := lt_of_le_of_ne (hz₁_min z hz) fun heq =>
        hzz₁ (hfq_inj z (hR_sub_q z hz) z₁ (hR_sub_q z₁ hz₁R) heq.symm)
      exact le_of_lt ((side_pos_iff_raySlope_lt (hsep_q z₁ (hR_sub_q z₁ hz₁R))
        (hsep_q z (hR_sub_q z hz))).mpr hlt)
  have hz₂_nonneg : ∀ z ∈ R, 0 ≤ side q z z₂ := by
    intro z hz
    by_cases hzz₂ : z = z₂
    · subst hzz₂; simp [side_self_right]
    · have hlt : fq z < fq z₂ := lt_of_le_of_ne (hz₂_max z hz) fun heq =>
        hzz₂ (hfq_inj z (hR_sub_q z hz) z₂ (hR_sub_q z₂ hz₂R) heq)
      exact le_of_lt ((side_pos_iff_raySlope_lt (hsep_q z (hR_sub_q z hz))
        (hsep_q z₂ (hR_sub_q z₂ hz₂R))).mpr hlt)
  have hsum_z₁ := (sum_mul_side_eq_zero hw_sum hw_cm z₁).1
  rw [Finset.sum_insert hp'_notR] at hsum_z₁
  have hrest₁ : 0 ≤ ∑ z ∈ R, w z * side q z₁ z :=
    Finset.sum_nonneg fun z hz => mul_nonneg (hw_nonneg z (Finset.mem_insert_of_mem hz))
      (hz₁_nonneg z hz)
  have hqz₁_ne : q ≠ z₁ := (Finset.mem_erase.mp hz₁R).1.symm
  have hp'z₁_ne : p' ≠ z₁ := fun h => hp'_notR (h ▸ hz₁R)
  have hside_qz₁p'_ne : side q z₁ p' ≠ 0 :=
    side_ne_zero_of_genPos hA₁
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩))
      (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hz₁R))
      (Finset.mem_insert_self p' _) hqz₁_ne hp'q.symm hp'z₁_ne.symm
  have hqz₁p'_neg : side q z₁ p' < 0 := by
    refine lt_of_le_of_ne ?_ hside_qz₁p'_ne
    nlinarith
  have hsum_z₂ := (sum_mul_side_eq_zero hw_sum hw_cm z₂).2
  rw [Finset.sum_insert hp'_notR] at hsum_z₂
  have hrest₂ : 0 ≤ ∑ z ∈ R, w z * side q z z₂ :=
    Finset.sum_nonneg fun z hz => mul_nonneg (hw_nonneg z (Finset.mem_insert_of_mem hz))
      (hz₂_nonneg z hz)
  have hqz₂_ne : q ≠ z₂ := (Finset.mem_erase.mp hz₂R).1.symm
  have hp'z₂_ne : p' ≠ z₂ := fun h => hp'_notR (h ▸ hz₂R)
  have hside_qp'z₂_ne : side q p' z₂ ≠ 0 :=
    side_ne_zero_of_genPos hA₁
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩))
      (Finset.mem_insert_self p' _)
      (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hz₂R)) hp'q.symm hqz₂_ne hp'z₂_ne
  have hqp'z₂_neg : side q p' z₂ < 0 := by
    refine lt_of_le_of_ne ?_ hside_qp'z₂_ne
    nlinarith
  have hq_erp : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hz₁_erq : z₁ ∈ (A.erase p).erase q := hz₁R
  have hz₂_erq : z₂ ∈ (A.erase p).erase q := hz₂R
  have hqz₁p_neg : side q z₁ p < 0 := by
    have := hsame q hq_erp z₁ hz₁_erq
    nlinarith
  have hqpz₂_neg : side q p z₂ < 0 := by
    have := hsame q hq_erp z₂ hz₂_erq
    rw [side_swap23 q p z₂, side_swap23 q p' z₂] at *
    nlinarith
  have hpz₁_ne : p ≠ z₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₁R)).1.symm
  have hpz₂_ne : p ≠ z₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₂R)).1.symm
  have hpqz₂_pos : 0 < side p q z₂ := by rw [side_swap12]; linarith
  have hpz₁q_pos : 0 < side p z₁ q := by
    have : side p z₁ q = -side q z₁ p := by unfold side; ring
    linarith
  have hpz₁z₂_pos : 0 < side p z₁ z₂ := by linarith [cramer_sum q p z₁ z₂]
  have hq_in3 : q ∈ convexHull ℝ ({p, z₁, z₂} : Set P) :=
    (mem_convexHull_three_iff hpz₁_ne hpz₂_ne hz₁z₂_ne
      (ne_of_gt hpz₁z₂_pos) (ne_of_gt hqz₁z₂_pos)
      (ne_of_gt hpqz₂_pos) (ne_of_gt hpz₁q_pos)).mpr
      (Or.inl ⟨hpz₁z₂_pos, hqz₁z₂_pos, hpqz₂_pos, hpz₁q_pos⟩)
  have hsub3 : ({p, z₁, z₂} : Set P) ⊆ ((A.erase q : Finset P) : Set P) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hx ⊢
    rcases hx with hx | hx | hx
    · rw [hx]; exact Finset.mem_erase.mpr ⟨hpq, hp⟩
    · rw [hx]; exact hR_sub_q z₁ hz₁R
    · rw [hx]; exact hR_sub_q z₂ hz₂R
  exact hq_ext (convexHull_mono hsub3 hq_in3)

lemma side_perm_ne_zero {x y z : P} (h : side x y z ≠ 0) :
    side x z y ≠ 0 ∧ side y x z ≠ 0 ∧ side y z x ≠ 0 ∧ side z x y ≠ 0 ∧ side z y x ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [side_swap23]; exact neg_ne_zero.mpr h
  · rw [side_swap12]; exact neg_ne_zero.mpr h
  · rw [side_rot]; exact h
  · rw [← side_rot]; exact h
  · rw [side_swap13]; exact neg_ne_zero.mpr h

lemma side_ne_zero_of_insert_ray {S : Finset P} {p' : P}
    (hS_pair : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → side a b c ≠ 0)
    (hp'_notS : p' ∉ S)
    (hray : ∀ x ∈ S, ∀ y ∈ S.erase x, side x y p' ≠ 0) :
    GeneralPosition (insert p' S) := by
  apply genPos_of_forall_side_ne_zero
  intro a ha b hb c hc hab hac hbc
  simp only [Finset.mem_insert] at ha hb hc
  rcases ha with rfl | haS <;> rcases hb with rfl | hbS <;> rcases hc with rfl | hcS
  · exact absurd rfl hab
  · exact absurd rfl hab
  · exact absurd rfl hac
  · exact (side_perm_ne_zero (hray b hbS c (Finset.mem_erase.mpr ⟨hbc.symm, hcS⟩))).2.2.2.1
  · exact absurd rfl hbc
  · exact (side_perm_ne_zero (hray a haS c (Finset.mem_erase.mpr ⟨hac.symm, hcS⟩))).1
  · exact hray a haS b (Finset.mem_erase.mpr ⟨hab.symm, hbS⟩)
  · exact hS_pair a haS b hbS c hcS hab hac hbc

lemma side_xp_xq_eq {p q u_p xq_pt x : P} {c_p y lam : ℝ} (hcp_ne : c_p ≠ 0)
    (hcp_det : (q 0 - p 0) * u_p 1 - (q 1 - p 1) * u_p 0 = -c_p)
    (hxq_eq : xq_pt = (p + (y / c_p) • u_p) + lam • (q - p)) :
    side (p + (y / c_p) • u_p) xq_pt x = lam * (side p q x + y) := by
  rw [hxq_eq]
  have h1 : side (p + (y / c_p) • u_p) ((p + (y / c_p) • u_p) + lam • (q - p)) x =
      lam * (side p q x - (y / c_p) * ((q 0 - p 0) * u_p 1 - (q 1 - p 1) * u_p 0)) := by
    unfold side
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [h1, hcp_det, mul_neg, div_mul_cancel₀ y hcp_ne]
  ring

lemma side_ray_level {p q b u : P} {c y : ℝ} (hc_ne : c ≠ 0)
    (hdet : (q 0 - p 0) * u 1 - (q 1 - p 1) * u 0 = -c) :
    side p q (b + (y / c) • u) = side p q b - y := by
  have h1 : side p q (b + (y / c) • u) =
      side p q b + (y / c) * ((q 0 - p 0) * u 1 - (q 1 - p 1) * u 0) := by
    unfold side
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h1, hdet, mul_neg, div_mul_cancel₀ y hc_ne]
  ring

lemma side_ray_affine (x z b u : P) (c y : ℝ) :
    side x z (b + (y / c) • u) =
      side x z b + y * (((z 0 - x 0) * u 1 - (z 1 - x 1) * u 0) / c) := by
  unfold side
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

lemma linForm_pos_of_cramer_jump {p q b₁ u_q xp_pt : P} {w₁ w₂ s_scale lam aq' bq' : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hlam : 0 < lam)
    (hu_q_eq : u_q = -(w₂ • (b₁ - q) + w₁ • (p - q)))
    (hxp_eq : xp_pt = (q + s_scale • u_q) - lam • (q - p))
    (hsame : 0 < side q b₁ p * side q b₁ xp_pt)
    (hneg_b₁ : linForm aq' bq' (b₁ - q) < 0)
    (hneg_xp : linForm aq' bq' (xp_pt - q) < 0) :
    0 < linForm aq' bq' u_q := by
  let D₀ := side q b₁ xp_pt
  let D₁ := side q (q - u_q) xp_pt
  let D₂ := side q b₁ (q - u_q)
  have hD₀_ne : D₀ ≠ 0 := by
    intro h0; dsimp only [D₀] at h0; rw [h0, mul_zero] at hsame; linarith
  have hD₂_eq : D₂ = w₁ * side q b₁ p := by
    dsimp only [D₂]; rw [hu_q_eq]; unfold side
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hD₁_eq : D₁ = lam * w₂ * side q b₁ p := by
    dsimp only [D₁]; rw [hxp_eq, hu_q_eq]; unfold side
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcramer_vec : ∀ i : Fin 2,
      D₀ * (-u_q i) = D₁ * (b₁ i - q i) + D₂ * (xp_pt i - q i) := by
    intro i; fin_cases i
    · change D₀ * (-u_q 0) = D₁ * (b₁ 0 - q 0) + D₂ * (xp_pt 0 - q 0)
      dsimp only [D₀, D₁, D₂]; unfold side; simp only [PiLp.sub_apply]; ring
    · change D₀ * (-u_q 1) = D₁ * (b₁ 1 - q 1) + D₂ * (xp_pt 1 - q 1)
      dsimp only [D₀, D₁, D₂]; unfold side; simp only [PiLp.sub_apply]; ring
  have hlin_comb : D₀ * linForm aq' bq' (-u_q) =
      D₁ * linForm aq' bq' (b₁ - q) + D₂ * linForm aq' bq' (xp_pt - q) := by
    unfold linForm
    simp only [PiLp.neg_apply, PiLp.sub_apply]
    linear_combination aq' * hcramer_vec 0 + bq' * hcramer_vec 1
  have hD₀D₁ : 0 < D₀ * D₁ := by
    calc (0 : ℝ) < (lam * w₂) * (side q b₁ p * side q b₁ xp_pt) :=
          mul_pos (mul_pos hlam hw₂) hsame
      _ = D₀ * D₁ := by rw [hD₁_eq]; dsimp only [D₀]; ring
  have hD₀D₂ : 0 < D₀ * D₂ := by
    calc (0 : ℝ) < w₁ * (side q b₁ p * side q b₁ xp_pt) := mul_pos hw₁ hsame
      _ = D₀ * D₂ := by rw [hD₂_eq]; dsimp only [D₀]; ring
  have hD₀_sq : 0 < D₀ ^ 2 := sq_pos_of_ne_zero hD₀_ne
  have hmul_neg : D₀ ^ 2 * linForm aq' bq' (-u_q) < 0 := by
    have : D₀ ^ 2 * linForm aq' bq' (-u_q) =
        (D₀ * D₁) * linForm aq' bq' (b₁ - q) + (D₀ * D₂) * linForm aq' bq' (xp_pt - q) := by
      linear_combination D₀ * hlin_comb
    rw [this]; nlinarith
  have hneg_uq' : linForm aq' bq' (-u_q) < 0 := by nlinarith
  have hneg_map : linForm aq' bq' (-u_q) = -linForm aq' bq' u_q := by
    unfold linForm; simp only [PiLp.neg_apply]; ring
  linarith

set_option maxHeartbeats 400000 in
lemma exists_score_increase {A : Finset P} (hA : GeneralPosition A)
    (hno : ¬ ∃ T ⊆ A, T.card ≤ 3 ∧ (A : Set P) ⊆ convexHull ℝ ((T : Finset P) : Set P)) :
    ∃ B : Finset P, GeneralPosition B ∧ B.card = A.card ∧ score A < score B := by
  obtain ⟨hA4, p, hp, q, hq, r_pos, hr_posA, r_neg, hr_negA,
    hp_ext, hq_ext, hr_pos, hr_neg, hhalf⟩ := exists_four_extreme_split hA hno
  have hpq : p ≠ q := by rintro rfl; rw [side_self_left] at hr_pos; linarith
  obtain ⟨ap, bp, hsep_p⟩ := exists_sep_linForm hp_ext
  obtain ⟨aq, bq, hsep_q⟩ := exists_sep_linForm hq_ext
  have hq_erp : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hp_erq : p ∈ A.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
  have hH_eq_p : (A.erase p).filter (fun z => 0 < (1 : ℝ) * side p q z) =
      A.filter (fun z => 0 < side p q z) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase, one_mul]
    exact ⟨fun ⟨⟨_, hz⟩, h⟩ => ⟨hz, h⟩,
      fun ⟨hz, h⟩ => ⟨⟨by rintro rfl; rw [side_self_mid] at h; linarith, hz⟩, h⟩⟩
  have hH_eq_q : (A.erase q).filter (fun z => 0 < (-1 : ℝ) * side q p z) =
      A.filter (fun z => 0 < side p q z) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_erase, neg_one_mul]
    rw [side_swap12 p q z, neg_neg]
    exact ⟨fun ⟨⟨_, hz⟩, h⟩ => ⟨hz, h⟩,
      fun ⟨hz, h⟩ => ⟨⟨by rintro rfl; rw [side_self_right] at h; linarith, hz⟩, h⟩⟩
  obtain ⟨u_p, _, _, _, _, Kp, _, _, _, _, _, _, hu_p_sep, hne_up, hpos_up, hneg_up,
    hKp_def, hKp_card, hKp_sub, hc_p_raw⟩ :=
    exists_halving_ray hA hA4 hp hq_erp hsep_p (Or.inl rfl) (by rw [hH_eq_p]; exact hhalf)
  obtain ⟨u_q, b₁, b₂, w₁, w₂, Kq, hb₁Kq, hb₂_erq, hb₁_ne_b₂, hw₁_pos, hw₂_pos, hu_q_eq,
    hu_q_sep, hne_uq, hpos_uq, hneg_uq, hKq_def, hKq_card, hKq_sub, hc_q_raw⟩ :=
    exists_halving_ray hA hA4 hq hp_erq hsep_q (Or.inr rfl) (by rw [hH_eq_q]; exact hhalf)
  let c_p : ℝ := -side p q (p + u_p)
  let c_q : ℝ := -side p q (q + u_q)
  have hc_p : 0 < c_p := by dsimp [c_p]; linarith
  have hc_q : 0 < c_q := by
    dsimp [c_q]; rw [← side_swap12 p q (q + u_q)] at *; linarith
  let Hpos := A.filter (fun z => 0 < side p q z)
  have hKp_H : Kp ⊆ Hpos := hKp_sub.trans (by rw [hH_eq_p])
  have hKq_H : Kq ⊆ Hpos := hKq_sub.trans (by rw [hH_eq_q])
  have hH_card_lt : Hpos.card < Kp.card + Kq.card := by
    have htot := card_pos_neg_line hA hp hq hpq
    have hneg_pos : 1 ≤ (A.filter (fun x => side p q x < 0)).card :=
      Finset.card_pos.mpr ⟨r_neg, Finset.mem_filter.mpr ⟨hr_negA, hr_neg⟩⟩
    rw [hKp_card, hKq_card]
    dsimp [Hpos]
    omega
  have hinter_ne : (Kp ∩ Kq).Nonempty := by
    apply Finset.card_pos.mp
    have hunion_le : (Kp ∪ Kq).card ≤ Hpos.card :=
      Finset.card_le_card (Finset.union_subset hKp_H hKq_H)
    have hcu := Finset.card_union_add_card_inter Kp Kq
    omega
  obtain ⟨zstar, hzstar⟩ := hinter_ne
  rcases Finset.mem_inter.mp hzstar with ⟨hzKp, hzKq⟩
  have hz_pos : 0 < side p q zstar := (Finset.mem_filter.mp (hKp_H hzKp)).2
  have hz_p : side p (p + u_p) zstar < 0 := by
    have := (Finset.mem_filter.mp (hKp_def ▸ hzKp)).2; linarith
  have hz_q : 0 < side q (q + u_q) zstar := by
    have := (Finset.mem_filter.mp (hKq_def ▸ hzKq)).2; linarith
  obtain ⟨m, hm_pos, hdiv⟩ := ray_divergence hpq hc_p hc_q hz_pos hz_p hz_q
  let xp : ℝ → P := fun y => p + (y / c_p) • u_p
  let xq : ℝ → P := fun y => q + (y / c_q) • u_q
  let dp : P → P → ℝ := fun x y => ((y 0 - x 0) * u_p 1 - (y 1 - x 1) * u_p 0) / c_p
  let dq : P → P → ℝ := fun x y => ((y 0 - x 0) * u_q 1 - (y 1 - x 1) * u_q 0) / c_q
  let M : ℝ := 1 + ∑ x ∈ A, |side p q x|
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]; linarith [Finset.sum_nonneg (fun x (_ : x ∈ A) => abs_nonneg (side p q x))]
  obtain ⟨T, hT_gt_M, hray_p, hray_q⟩ : ∃ T : ℝ, M < T ∧
      (∀ x ∈ A.erase p, ∀ y ∈ (A.erase p).erase x, side x y (xp T) ≠ 0) ∧
      (∀ x ∈ A.erase q, ∀ y ∈ (A.erase q).erase x, side x y (xq T) ≠ 0) := by
    let sum_p : ℝ := ∑ x ∈ A.erase p, ∑ y ∈ (A.erase p).erase x, |side x y p / dp x y|
    let sum_q : ℝ := ∑ x ∈ A.erase q, ∑ y ∈ (A.erase q).erase x, |side x y q / dq x y|
    let T₀ : ℝ := M + 1 + sum_p + sum_q
    have hsp_nonneg : 0 ≤ sum_p :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsq_nonneg : 0 ≤ sum_q :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨T₀, by dsimp [T₀]; linarith, ?_, ?_⟩
    · intro x hx y hy h0
      have haff : side x y (xp T₀) = side x y p + T₀ * dp x y :=
        side_ray_affine x y p u_p c_p T₀
      rw [haff] at h0
      have hy_erp : y ∈ A.erase p := Finset.mem_of_mem_erase hy
      have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      have hs_ne := side_ne_zero_of_genPos hA (Finset.mem_of_mem_erase hx)
        (Finset.mem_of_mem_erase hy_erp) hp hxy (Finset.ne_of_mem_erase hx)
        (Finset.ne_of_mem_erase hy_erp)
      have hdp_ne : dp x y ≠ 0 := by
        intro hd0; rw [hd0, mul_zero, add_zero] at h0; exact hs_ne h0
      have hT_eq : T₀ = -(side x y p / dp x y) := by
        rw [← neg_div, eq_div_iff hdp_ne]; linarith
      have hT_le_abs : T₀ ≤ |side x y p / dp x y| := by rw [hT_eq]; exact neg_le_abs _
      have hin_le : |side x y p / dp x y| ≤ ∑ z ∈ (A.erase p).erase x, |side x z p / dp x z| :=
        Finset.single_le_sum (f := fun z => |side x z p / dp x z|) (fun _ _ => abs_nonneg _) hy
      have hout_le : (∑ z ∈ (A.erase p).erase x, |side x z p / dp x z|) ≤ sum_p :=
        Finset.single_le_sum (f := fun w => ∑ z ∈ (A.erase p).erase w, |side w z p / dp w z|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx
      dsimp [T₀] at hT_le_abs
      linarith
    · intro x hx y hy h0
      have haff : side x y (xq T₀) = side x y q + T₀ * dq x y :=
        side_ray_affine x y q u_q c_q T₀
      rw [haff] at h0
      have hy_erq : y ∈ A.erase q := Finset.mem_of_mem_erase hy
      have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      have hs_ne := side_ne_zero_of_genPos hA (Finset.mem_of_mem_erase hx)
        (Finset.mem_of_mem_erase hy_erq) hq hxy (Finset.ne_of_mem_erase hx)
        (Finset.ne_of_mem_erase hy_erq)
      have hdq_ne : dq x y ≠ 0 := by
        intro hd0; rw [hd0, mul_zero, add_zero] at h0; exact hs_ne h0
      have hT_eq : T₀ = -(side x y q / dq x y) := by
        rw [← neg_div, eq_div_iff hdq_ne]; linarith
      have hT_le_abs : T₀ ≤ |side x y q / dq x y| := by rw [hT_eq]; exact neg_le_abs _
      have hin_le : |side x y q / dq x y| ≤ ∑ z ∈ (A.erase q).erase x, |side x z q / dq x z| :=
        Finset.single_le_sum (f := fun z => |side x z q / dq x z|) (fun _ _ => abs_nonneg _) hy
      have hout_le : (∑ z ∈ (A.erase q).erase x, |side x z q / dq x z|) ≤ sum_q :=
        Finset.single_le_sum (f := fun w => ∑ z ∈ (A.erase q).erase w, |side w z q / dq w z|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx
      dsimp [T₀] at hT_le_abs
      linarith
  have hT_pos : 0 < T := by linarith
  have hlam_pos : 0 < 1 + m * T := by nlinarith
  have hside_A_T : ∀ x ∈ A, 0 < side p q x + T := by
    intro x hx
    have hle : |side p q x| ≤ ∑ y ∈ A, |side p q y| :=
      Finset.single_le_sum (f := fun y => |side p q y|) (fun _ _ => abs_nonneg _) hx
    have habs := neg_abs_le (side p q x)
    dsimp [M] at hT_gt_M
    linarith
  have hcp_det : (q 0 - p 0) * u_p 1 - (q 1 - p 1) * u_p 0 = -c_p := by
    dsimp [c_p]; unfold side; simp only [PiLp.add_apply]; ring
  have hcq_det : (q 0 - p 0) * u_q 1 - (q 1 - p 1) * u_q 0 = -c_q := by
    dsimp [c_q]; unfold side; simp only [PiLp.add_apply]; ring
  have hd_T : xq T - xp T = (1 + m * T) • (q - p) := hdiv T
  have hside_xpxq : ∀ x : P, side (xp T) (xq T) x = (1 + m * T) * (side p q x + T) := by
    intro x
    have hxq_eq : xq T = xp T + (1 + m * T) • (q - p) := by rw [← hd_T]; abel
    exact side_xp_xq_eq (ne_of_gt hc_p) hcp_det hxq_eq
  have hxp_notA : xp T ∉ A := by
    intro hmem
    have hpos := hside_A_T (xp T) hmem
    have heq : side p q (xp T) = -T := by
      have h := side_ray_level (b := p) (y := T) (ne_of_gt hc_p) hcp_det
      rw [side_self_mid, zero_sub] at h
      exact h
    linarith
  have hxq_notA : xq T ∉ A := by
    intro hmem
    have hpos := hside_A_T (xq T) hmem
    have heq : side p q (xq T) = -T := by
      have h := side_ray_level (b := q) (y := T) (ne_of_gt hc_q) hcq_det
      rw [side_self_right, zero_sub] at h
      exact h
    linarith
  have hxp_ne_xq : xp T ≠ xq T := by
    intro heq
    have hd := hd_T
    rw [heq, sub_self] at hd
    have h0 : (0 : ℝ) • (q - p) = (1 + m * T) • (q - p) := by rw [zero_smul, hd]
    have := smul_right_inj_of_ne_zero (sub_ne_zero.mpr hpq.symm) h0
    linarith
  let A₁ := insert (xp T) (A.erase p)
  have hxp_not_erp : xp T ∉ A.erase p := fun h => hxp_notA (Finset.mem_of_mem_erase h)
  have hA₁_card : A₁.card = A.card := by
    rw [Finset.card_insert_of_notMem hxp_not_erp, Finset.card_erase_of_mem hp]
    have : 1 ≤ A.card := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  have hA₁_gp : GeneralPosition A₁ :=
    side_ne_zero_of_insert_ray
      (fun a ha b hb c hc => side_ne_zero_of_genPos hA
        (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) (Finset.mem_of_mem_erase hc))
      hxp_not_erp hray_p
  have hjump_p := score_le_of_halving_jump hA hA4 hp hsep_p hu_p_sep hne_up hpos_up hneg_up
    (div_pos hT_pos hc_p) hA₁_gp
  rcases lt_or_eq_of_le hjump_p.1 with hlt₁ | heq₁
  · exact ⟨A₁, hA₁_gp, hA₁_card, hlt₁⟩
  have hsame_p := hjump_p.2 heq₁
  have hq_mem_A₁ : q ∈ A₁ := Finset.mem_insert_of_mem hq_erp
  have hxp_ne_q : xp T ≠ q := fun h => hxp_notA (h ▸ hq)
  let R := (A.erase p).erase q
  have hA₁_erq : A₁.erase q = insert (xp T) R := Finset.erase_insert_of_ne hxp_ne_q
  let A₂ := insert (xq T) (A₁.erase q)
  have hxq_not_erq1 : xq T ∉ A₁.erase q := by
    rw [hA₁_erq, Finset.mem_insert]
    rintro (heq | hR)
    · exact hxp_ne_xq heq.symm
    · exact hxq_notA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hR))
  have hA₂_card : A₂.card = A.card := by
    rw [Finset.card_insert_of_notMem hxq_not_erq1, Finset.card_erase_of_mem hq_mem_A₁, hA₁_card]
    omega
  have hA₂_gp : GeneralPosition A₂ := by
    apply side_ne_zero_of_insert_ray
      (fun a ha b hb c hc => side_ne_zero_of_genPos hA₁_gp
        (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) (Finset.mem_of_mem_erase hc))
      hxq_not_erq1
    intro x hx y hy
    have hy' : y ∈ A₁.erase q := Finset.mem_of_mem_erase hy
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    rw [hA₁_erq] at hx hy'
    simp only [Finset.mem_insert] at hx hy'
    rcases hx with rfl | hxR <;> rcases hy' with rfl | hyR
    · exact absurd rfl hxy
    · have hyA : y ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyR)
      have hpos : 0 < side (xp T) (xq T) y := by
        rw [hside_xpxq y]; exact mul_pos hlam_pos (hside_A_T y hyA)
      exact (side_perm_ne_zero (ne_of_gt hpos)).1
    · have hxA : x ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR)
      have hpos : 0 < side (xp T) (xq T) x := by
        rw [hside_xpxq x]; exact mul_pos hlam_pos (hside_A_T x hxA)
      exact (side_perm_ne_zero (ne_of_gt hpos)).2.2.2.1
    · have hx_erq : x ∈ A.erase q :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxR).1,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR)⟩
      have hy_erq : y ∈ (A.erase q).erase x :=
        Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyR).1,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyR)⟩⟩
      exact hray_q x hx_erq y hy_erq
  have hq_ext₁ : q ∉ convexHull ℝ ((A₁.erase q : Finset P) : Set P) :=
    q_extreme_after_p_jump hA hp hq hr_posA hr_negA hr_pos hr_neg hq_ext hsep_q
      hxp_notA hA₁_gp hsame_p
  obtain ⟨aq', bq', hsep_q'⟩ := exists_sep_linForm hq_ext₁
  have hxp_Lq_neg : side q (q + u_q) (xp T) < 0 := by
    have hxp_eq : xp T = (q + (T / c_q) • u_q) - (1 + m * T) • (q - p) := by
      change xp T = xq T - (1 + m * T) • (q - p)
      rw [← hd_T]; abel
    have heq : side q (q + u_q) (xp T) = -(1 + m * T) * c_q := by
      rw [hxp_eq]; dsimp [c_q]; unfold side
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq]; nlinarith
  have hp_Lq_neg : side q (q + u_q) p < 0 := by
    have heq : side q (q + u_q) p = -c_q := by
      dsimp [c_q]; unfold side; simp only [PiLp.add_apply]; ring
    rw [heq]; linarith
  have hb₁_erq1 : b₁ ∈ A₁.erase q := by
    have hb₁H : b₁ ∈ Hpos := hKq_H hb₁Kq
    have hb₁_pos : 0 < side p q b₁ := (Finset.mem_filter.mp hb₁H).2
    have hb₁A : b₁ ∈ A := (Finset.mem_filter.mp hb₁H).1
    have hb₁p : b₁ ≠ p := by rintro rfl; rw [side_self_mid] at hb₁_pos; linarith
    have hb₁q : b₁ ≠ q := by rintro rfl; rw [side_self_right] at hb₁_pos; linarith
    rw [hA₁_erq]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb₁q, Finset.mem_erase.mpr ⟨hb₁p, hb₁A⟩⟩)
  have hu_q_sep' : 0 < linForm aq' bq' u_q := by
    by_cases hb₂p : b₂ = p
    · have hu_q_eq_p : u_q = -(w₂ • (b₁ - q) + w₁ • (p - q)) := hb₂p ▸ hu_q_eq
      have hb₁H : b₁ ∈ Hpos := hKq_H hb₁Kq
      have hb₁_pos : 0 < side p q b₁ := (Finset.mem_filter.mp hb₁H).2
      have hb₁A : b₁ ∈ A := (Finset.mem_filter.mp hb₁H).1
      have hb₁p : b₁ ≠ p := by rintro rfl; rw [side_self_mid] at hb₁_pos; linarith
      have hb₁q : b₁ ≠ q := by rintro rfl; rw [side_self_right] at hb₁_pos; linarith
      have hb₁_erp : b₁ ∈ A.erase p := Finset.mem_erase.mpr ⟨hb₁p, hb₁A⟩
      have hsame_qb₁ : 0 < side q b₁ p * side q b₁ (xp T) :=
        hsame_p q hq_erp b₁ (Finset.mem_erase.mpr ⟨hb₁q, hb₁_erp⟩)
      have hxp_eq : xp T = (q + (T / c_q) • u_q) - (1 + m * T) • (q - p) := by
        change xp T = xq T - (1 + m * T) • (q - p)
        rw [← hd_T]; abel
      have hxp_erq1 : xp T ∈ A₁.erase q := by rw [hA₁_erq]; exact Finset.mem_insert_self _ _
      exact linForm_pos_of_cramer_jump hw₁_pos hw₂_pos hlam_pos hu_q_eq_p hxp_eq hsame_qb₁
        (hsep_q' b₁ hb₁_erq1) (hsep_q' (xp T) hxp_erq1)
    · have hb₂_erq1 : b₂ ∈ A₁.erase q := by
        rw [hA₁_erq]
        have hb₂q : b₂ ≠ q := Finset.ne_of_mem_erase hb₂_erq
        have hb₂A : b₂ ∈ A := Finset.mem_of_mem_erase hb₂_erq
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hb₂q, Finset.mem_erase.mpr ⟨hb₂p, hb₂A⟩⟩)
      have hneg₁ := hsep_q' b₁ hb₁_erq1
      have hneg₂ := hsep_q' b₂ hb₂_erq1
      have heq : linForm aq' bq' u_q =
          -w₂ * linForm aq' bq' (b₁ - q) - w₁ * linForm aq' bq' (b₂ - q) := by
        rw [hu_q_eq]; unfold linForm
        simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      rw [heq]; nlinarith
  have hA_erq_eq : A.erase q = insert p R := by
    ext x; simp only [R, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hxq, hxA⟩
      by_cases hxp : x = p
      · exact Or.inl hxp
      · exact Or.inr ⟨hxq, hxp, hxA⟩
    · rintro (rfl | ⟨hxq, _, hxA⟩)
      · exact ⟨hpq, hp⟩
      · exact ⟨hxq, hxA⟩
  have hne_uq1 : ∀ w ∈ A₁.erase q, side q (q + u_q) w ≠ 0 := by
    rw [hA₁_erq]
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwR
    · exact ne_of_lt hxp_Lq_neg
    · exact hne_uq w (by rw [hA_erq_eq]; exact Finset.mem_insert_of_mem hwR)
  have hpos_uq1 : ((A₁.erase q).filter (fun w => 0 < side q (q + u_q) w)).card ≤ A₁.card / 2 := by
    have heq : (A₁.erase q).filter (fun w => 0 < side q (q + u_q) w) =
        (A.erase q).filter (fun w => 0 < side q (q + u_q) w) := by
      rw [hA₁_erq, hA_erq_eq, Finset.filter_insert, if_neg (by linarith),
        Finset.filter_insert, if_neg (by linarith)]
    rw [heq, hA₁_card]; exact hpos_uq
  have hneg_uq1 : ((A₁.erase q).filter (fun w => side q (q + u_q) w < 0)).card ≤ A₁.card / 2 := by
    have hp_notR : p ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hxp_notR : xp T ∉ R := fun h =>
      hxp_notA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hc1 : ((A₁.erase q).filter (fun w => side q (q + u_q) w < 0)).card =
        (R.filter (fun w => side q (q + u_q) w < 0)).card + 1 := by
      rw [hA₁_erq, Finset.filter_insert, if_pos hxp_Lq_neg,
        Finset.card_insert_of_notMem (by simp [hxp_notR])]
    have hc2 : ((A.erase q).filter (fun w => side q (q + u_q) w < 0)).card =
        (R.filter (fun w => side q (q + u_q) w < 0)).card + 1 := by
      rw [hA_erq_eq, Finset.filter_insert, if_pos hp_Lq_neg,
        Finset.card_insert_of_notMem (by simp [hp_notR])]
    rw [hc1, ← hc2, hA₁_card]; exact hneg_uq
  have hjump_q := score_le_of_halving_jump hA₁_gp (by rw [hA₁_card]; exact hA4)
    hq_mem_A₁ hsep_q' hu_q_sep' hne_uq1 hpos_uq1 hneg_uq1 (div_pos hT_pos hc_q) hA₂_gp
  rcases lt_or_eq_of_le hjump_q.1 with hlt₂ | heq₂
  · change score A = score A₁ at heq₁
    change score A₁ < score A₂ at hlt₂
    exact ⟨A₂, hA₂_gp, hA₂_card, heq₁.trans_lt hlt₂⟩
  exfalso
  have hsame_q := hjump_q.2 heq₂
  have hr_neg_erp : r_neg ∈ A.erase p := by
    refine Finset.mem_erase.mpr ⟨?_, hr_negA⟩
    rintro rfl; rw [side_self_mid] at hr_neg; linarith
  have hr_neg_ne_q : r_neg ≠ q := by
    rintro rfl; rw [side_self_right] at hr_neg; linarith
  have hsame_qr : 0 < side q r_neg p * side q r_neg (xp T) :=
    hsame_p q hq_erp r_neg (Finset.mem_erase.mpr ⟨hr_neg_ne_q, hr_neg_erp⟩)
  have hqrp_neg : side q r_neg p < 0 := by rw [side_rot p q r_neg]; exact hr_neg
  have hqrxp_neg : side q r_neg (xp T) < 0 := by nlinarith
  have hxprq_pos : 0 < side (xp T) r_neg q := by
    have : side (xp T) r_neg q = -side q r_neg (xp T) := by unfold side; ring
    linarith
  have hxp_erq1 : xp T ∈ A₁.erase q := by rw [hA₁_erq]; exact Finset.mem_insert_self _ _
  have hr_erq1 : r_neg ∈ (A₁.erase q).erase (xp T) := by
    refine Finset.mem_erase.mpr ⟨fun h => hxp_notA (h ▸ hr_negA), ?_⟩
    rw [hA₁_erq]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hr_neg_ne_q, hr_neg_erp⟩)
  have hsame_xpr : 0 < side (xp T) r_neg q * side (xp T) r_neg (xq T) :=
    hsame_q (xp T) hxp_erq1 r_neg hr_erq1
  have hxprxq_pos : 0 < side (xp T) r_neg (xq T) := by nlinarith
  have hxpxqr_pos : 0 < side (xp T) (xq T) r_neg := by
    rw [hside_xpxq r_neg]; exact mul_pos hlam_pos (hside_A_T r_neg hr_negA)
  rw [side_swap23 (xp T) (xq T) r_neg] at hxprxq_pos
  linarith

lemma hull_theorem : OMA.R_wp_crossing_number_R1.H2 := by
  intro A hA hmin
  by_contra hno
  obtain ⟨B, hB, hcard, hlt⟩ := exists_score_increase hA hno
  have h1 := crossing_identity A hA
  have h2 := crossing_identity B hB
  rw [hcard] at h2
  have hle := hmin B hB hcard
  omega

end Helpers

theorem OMA.solution : OMA.R_wp_crossing_number_R1.H2 :=
  hull_theorem
