import OMAStatements.S_mo_331250
open OMA.S_mo_331250

namespace Coin331250

lemma below_max (a : ℝ) (h t : WithTop ℚ) :
    below a (max h t) ↔ below a h ∨ below a t := by
  cases h <;> cases t
  · simp [below]
  · change True ↔ True ∨ _
    simp
  · change True ↔ _ ∨ True
    simp
  · rename_i h t
    rcases le_total h t with e | e
    · rw [show max (h : WithTop ℚ) (t : WithTop ℚ) = (t : WithTop ℚ) from
            max_eq_right (WithTop.coe_le_coe.mpr e)]
      change a < (t : ℝ) ↔ a < (h : ℝ) ∨ a < (t : ℝ)
      exact (or_iff_right_of_imp (fun H => lt_of_lt_of_le H (by exact_mod_cast e))).symm
    · rw [show max (h : WithTop ℚ) (t : WithTop ℚ) = (h : WithTop ℚ) from
            max_eq_left (WithTop.coe_le_coe.mpr e)]
      change a < (h : ℝ) ↔ a < (h : ℝ) ∨ a < (t : ℝ)
      exact (or_iff_left_of_imp (fun H => lt_of_lt_of_le H (by exact_mod_cast e))).symm

lemma below_fold (a : ℝ) (L : List (WithTop ℚ)) (b : WithTop ℚ) :
    below a (L.foldl max b) ↔ below a b ∨ ∃ c ∈ L, below a c := by
  induction L generalizing b with
  | nil => simp
  | cons c L ih =>
    rw [List.foldl_cons, ih, below_max]
    simp only [List.mem_cons]
    constructor
    · rintro ((hb | hc) | ⟨d, hd, he⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨c, Or.inl rfl, hc⟩
      · exact Or.inr ⟨d, Or.inr hd, he⟩
    · rintro (hb | ⟨d, rfl | hd, he⟩)
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr he)
      · exact Or.inr ⟨d, hd, he⟩

lemma fold_nonneg (L : List (WithTop ℚ)) (b : WithTop ℚ) (hb : 0 ≤ b) :
    0 ≤ L.foldl max b := by
  induction L generalizing b with
  | nil => exact hb
  | cons c L ih => exact ih _ (hb.trans (le_max_left _ _))

lemma combine_nonneg (h t : WithTop ℚ) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    0 ≤ combine h t := by
  cases h <;> cases t
  · exact le_top
  · exact ht
  · rename_i h
    change (0 : WithTop ℚ) ≤ ((1 + h : ℚ) : WithTop ℚ)
    exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp hh; linarith)
  · rename_i h t
    have H : 0 ≤ h := WithTop.coe_le_coe.mp hh
    have T : 0 ≤ t := WithTop.coe_le_coe.mp ht
    exact WithTop.coe_le_coe.mpr (le_min T (div_nonneg (mul_nonneg T (by linarith)) (by linarith)))

lemma threshold_nonneg (n j : ℕ) : 0 ≤ threshold n j := by
  induction n generalizing j with
  | zero =>
    rw [threshold]
    split <;> simp
  | succ n ih =>
    rw [threshold]
    dsimp only
    split
    · exact le_top
    split
    · exact le_rfl
    exact fold_nonneg _ _ (combine_nonneg _ _ (ih _) (ih _))

lemma threshold_split {n j : ℕ} {a : ℝ} (hj : 2^n < j) (hk : j ≤ 2 * 2^n) :
    below a (threshold (n+1) j) ↔
      ∃ i : ℕ, j - 2^n ≤ i ∧ i ≤ 2^n ∧
        below a (combine (threshold n i) (threshold n (j-i))) := by
  rw [threshold]
  dsimp only
  rw [if_neg (not_le.mpr hj), if_neg (not_lt.mpr hk), below_fold]
  constructor
  · rintro (hb | ⟨c, hc, hb⟩)
    · refine ⟨j - 2^n, le_rfl, by omega, ?_⟩
      rwa [show j - (j - 2^n) = 2^n by omega]
    · rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
      have := List.mem_range.mp hu
      exact ⟨j - 2^n + u, by omega, by omega, hb⟩
  · rintro ⟨i, hi, hi', hb⟩
    right
    refine ⟨_, List.mem_map.mpr ⟨i - (j - 2^n), List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    rwa [show j - 2^n + (i - (j - 2^n)) = i by omega]

lemma combine_real (a : ℝ) (h t : ℚ) :
    below a (combine (h : WithTop ℚ) (t : WithTop ℚ)) ↔
    a < (t : ℝ) ∧ a < (t : ℝ) * (1 + (h : ℝ)) / (1 + (t : ℝ)) := by
  change a < ((min t (t * (1 + h) / (1 + t)) : ℚ) : ℝ) ↔ _
  rw [Rat.cast_min, lt_min_iff]
  push_cast
  rfl

lemma combine_real_top (a : ℝ) (h : ℚ) :
    below a (combine (h : WithTop ℚ) ⊤) ↔ a < 1 + (h : ℝ) := by
  change a < ((1 + h : ℚ) : ℝ) ↔ _
  push_cast
  rfl

lemma combine_upper {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (hx' : x < 1)
    (h t : WithTop ℚ) (hh : 0 ≤ h)
    (H : a ≤ x ∨ below (a-x) h) (T : below (a/(1-x)) t) :
    below a (combine h t) := by
  have hd : 0 < 1-x := by linarith
  cases h with
  | top =>
    cases t with
    | top => exact trivial
    | coe t =>
      change a/(1-x) < (t : ℝ) at T
      change a < (t : ℝ)
      have ht := (div_lt_iff₀ hd).mp T
      have ht0 : 0 < (t : ℝ) := lt_trans (div_pos ha hd) T
      nlinarith
  | coe h =>
    have hh' : 0 ≤ (h : ℝ) := by exact_mod_cast (WithTop.coe_le_coe.mp hh)
    have H' : a-x ≤ (h : ℝ) := by
      rcases H with H | H
      · linarith
      · exact le_of_lt H
    cases t with
    | top =>
      rw [combine_real_top]
      linarith
    | coe t =>
      change a/(1-x) < (t : ℝ) at T
      have ht := (div_lt_iff₀ hd).mp T
      have ht0 : 0 < (t : ℝ) := lt_trans (div_pos ha hd) T
      rw [combine_real]
      constructor
      · nlinarith
      · apply (lt_div_iff₀ (by linarith)).mpr
        have := mul_le_mul_of_nonneg_right H' ht0.le
        nlinarith

lemma combine_lower {a : ℝ} (ha : 0 < a) (h t : WithTop ℚ)
    (hb : below a (combine h t)) :
    ∃ l u : ℝ, l < u ∧ ∀ x : ℝ, l < x → x < u →
      0 < x ∧ x < 1 ∧ (a ≤ x ∨ below (a-x) h) ∧ below (a/(1-x)) t := by
  cases h with
  | top =>
    cases t with
    | top =>
      exact ⟨0, 1, zero_lt_one, fun x hx hu => ⟨hx, hu, Or.inr trivial, trivial⟩⟩
    | coe t =>
      change a < (t : ℝ) at hb
      have ht := ha.trans hb
      refine ⟨0, 1-a/(t : ℝ), ?_, fun x hx hu => ⟨hx, ?_, Or.inr trivial, ?_⟩⟩
      · have := (div_lt_iff₀ ht).mpr (show a < 1 * (t : ℝ) by simpa using hb)
        linarith
      · have := div_pos ha ht
        linarith
      · change a/(1-x) < (t : ℝ)
        have hp := div_pos ha ht
        apply (div_lt_iff₀ (by linarith)).mpr
        have := (div_lt_iff₀ ht).mp (show a/(t : ℝ) < 1-x by linarith)
        simpa [mul_comm] using this
  | coe h =>
    cases t with
    | top =>
      rw [combine_real_top] at hb
      refine ⟨max 0 (a-(h : ℝ)), 1, max_lt zero_lt_one (by linarith), ?_⟩
      intro x hx hu
      exact ⟨(le_max_left _ _).trans_lt hx, hu, Or.inr (by
        change a-x < (h : ℝ)
        have := (le_max_right 0 (a-(h : ℝ))).trans_lt hx
        linarith), trivial⟩
    | coe t =>
      rw [combine_real] at hb
      have ht := ha.trans hb.1
      refine ⟨max 0 (a-(h : ℝ)), 1-a/(t : ℝ), max_lt ?_ ?_, ?_⟩
      · have := (div_lt_iff₀ ht).mpr (show a < 1 * (t : ℝ) by simpa using hb.1)
        linarith
      · apply (lt_sub_iff_add_lt.mpr ?_)
        have q := (lt_div_iff₀ (show 0 < 1+(t : ℝ) by linarith)).mp hb.2
        have r : a/(t : ℝ) < 1-(a-(h : ℝ)) := by
          apply (div_lt_iff₀ ht).mpr
          nlinarith
        linarith
      · intro x hx hu
        have hp := div_pos ha ht
        refine ⟨(le_max_left _ _).trans_lt hx, by linarith, Or.inr ?_, ?_⟩
        · change a-x < (h : ℝ)
          have := (le_max_right 0 (a-(h : ℝ))).trans_lt hx
          linarith
        · change a/(1-x) < (t : ℝ)
          apply (div_lt_iff₀ (by linarith)).mpr
          have := (div_lt_iff₀ ht).mp (show a/(t : ℝ) < 1-x by linarith)
          simpa [mul_comm] using this

noncomputable def leaves (s : ℝ → ℝ) : ℕ → ℝ → ℕ
  | 0, _ => 0
  | n+1, a =>
    (if a ≤ s a then 2^n else leaves s n (a-s a)) +
    (if 1 ≤ s a then 0 else leaves s n (a/(1-s a)))

lemma leaves_bound (s : ℝ → ℝ) (n : ℕ) (a : ℝ) : leaves s n a ≤ 2^n := by
  induction n generalizing a with
  | zero => simp [leaves]
  | succ n ih =>
    rw [leaves, pow_succ]
    have H := ih (a-s a)
    have T := ih (a/(1-s a))
    split <;> split <;> omega

lemma leaves_win (s : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    winBy s n a = (leaves s n a : ℝ) / 2^n := by
  induction n generalizing a with
  | zero => simp [winBy, leaves]
  | succ n ih =>
    rw [winBy, leaves]
    have p : (2 : ℝ)^n ≠ 0 := by positivity
    by_cases H : a ≤ s a <;> by_cases T : 1 ≤ s a <;>
      simp only [H, T, if_true, if_false, ih, pow_succ] <;>
      push_cast <;> field_simp <;> ring

lemma leaves_upper (s : ℝ → ℝ) (hs : Admissible s) (n : ℕ) (a : ℝ)
    (ha : 0 < a) (j : ℕ) (hj : j ≤ leaves s n a) : below a (threshold n j) := by
  induction n generalizing a j with
  | zero =>
    have : j = 0 := by simpa [leaves] using hj
    subst j
    simp [threshold, below]
  | succ n ih =>
    by_cases hj' : j ≤ 2^n
    · simp [threshold, hj', below]
    have hk : j ≤ 2 * 2^n := by
      have := hj.trans (leaves_bound s (n+1) a)
      rw [pow_succ] at this
      omega
    apply (threshold_split (not_le.mp hj') hk).mpr
    let x := s a
    let H := if a ≤ x then 2^n else leaves s n (a-x)
    let T := if 1 ≤ x then 0 else leaves s n (a/(1-x))
    have hjHT : j ≤ H + T := hj
    have hH : H ≤ 2^n := by
      dsimp [H]
      split
      · exact le_rfl
      · exact leaves_bound _ _ _
    have hT : T ≤ 2^n := by
      dsimp [T]
      split
      · exact Nat.zero_le _
      · exact leaves_bound _ _ _
    have hx : x < 1 := by
      by_contra! h
      have : T = 0 := if_pos h
      omega
    refine ⟨H, by omega, hH, combine_upper ha (hs a ha) hx _ _ (threshold_nonneg _ _) ?_ ?_⟩
    · by_cases h : a ≤ x
      · exact Or.inl h
      · exact Or.inr (ih _ (sub_pos.mpr (lt_of_not_ge h)) _ (by simp [H, h]))
    · apply ih _ (div_pos ha (sub_pos.mpr hx))
      have he : T = leaves s n (a/(1-x)) := if_neg (not_le.mpr hx)
      omega

lemma stake_avoiding (a l u : ℝ) (F : Finset ℝ) (hl : l < u) (ha : 0 < a)
    (bounds : ∀ x : ℝ, l < x → x < u → 0 < x ∧ x < 1) :
    ∃ x : ℝ, l < x ∧ x < u ∧ a-x ∉ F ∧ a/(1-x) ∉ F := by
  classical
  let B := F.image (fun b => a-b) ∪ F.image (fun b => 1-a/b)
  have he : ∃ x ∈ Set.Ioo l u, x ∉ B := by
    by_contra! h
    exact (Set.Ioo_infinite hl).not_finite (B.finite_toSet.subset h)
  obtain ⟨x, ⟨hx, hu⟩, hb⟩ := he
  obtain ⟨hx0, hx1⟩ := bounds x hx hu
  refine ⟨x, hx, hu, ?_, ?_⟩
  · intro hm
    apply hb
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hm, by ring⟩)
  · intro hm
    apply hb
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨_, hm, ?_⟩
    have H := ne_of_gt (sub_pos.mpr hx1)
    field_simp [ha.ne', H]
    ring

def Certificate (n : ℕ) (a : ℝ) (j : ℕ) (F : Finset ℝ) : Prop :=
  ∃ (B : Finset ℝ) (p : ℝ → ℝ), Disjoint B F ∧ Admissible p ∧
    ∀ s : ℝ → ℝ, (∀ b ∈ B, s b = p b) → j ≤ leaves s n a

lemma leaves_lower (n : ℕ) (a : ℝ) (ha : 0 < a) (j : ℕ)
    (hb : below a (threshold n j)) (F : Finset ℝ) (hF : a ∉ F) :
    Certificate n a j F := by
  classical
  induction n generalizing a j F with
  | zero =>
    have hj : j = 0 := by
      by_contra h
      rw [threshold, if_neg h] at hb
      exact (not_lt.mpr ha.le) (by simpa [below] using hb)
    subst j
    exact ⟨∅, fun _ => 1, by simp, fun _ _ => zero_lt_one, fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    by_cases hj : j ≤ 2^n
    · refine ⟨{a}, fun _ => max a 1, ?_, fun _ _ => zero_lt_one.trans_le (le_max_right _ _), ?_⟩
      · simpa using hF
      · intro s hs
        have hsa : s a = max a 1 := hs a (by simp)
        rw [leaves, hsa, if_pos (le_max_left _ _), if_pos (le_max_right _ _), Nat.add_zero]
        exact hj
    have hj' : j ≤ 2 * 2^n := by
      by_contra! h
      rw [threshold] at hb
      dsimp only at hb
      rw [if_neg hj, if_pos h] at hb
      exact (not_lt.mpr ha.le) (by simpa [below] using hb)
    obtain ⟨i, hi, hi', hc⟩ := (threshold_split (not_le.mp hj) hj').mp hb
    obtain ⟨l, u, hlu, hlu'⟩ := combine_lower ha _ _ hc
    obtain ⟨x, hxl, hxu, hxf, htf⟩ :=
      stake_avoiding a l u F hlu ha (fun y hy hy' => ⟨(hlu' y hy hy').1, (hlu' y hy hy').2.1⟩)
    obtain ⟨hx, hx', hh, ht⟩ := hlu' x hxl hxu
    let b := a-x
    let c := a/(1-x)
    change b ∉ F at hxf
    change c ∉ F at htf
    have hba : b < a := by dsimp [b]; linarith
    have hca : a < c := by
      dsimp [c]
      apply (lt_div_iff₀ (sub_pos.mpr hx')).mpr
      nlinarith [mul_pos ha hx]
    have hcpos : 0 < c := ha.trans hca
    have hHead : ∃ (H : Finset ℝ) (p : ℝ → ℝ),
        Disjoint H (insert a (insert c F)) ∧ Admissible p ∧
        ∀ s : ℝ → ℝ, (∀ d ∈ H, s d = p d) →
          i ≤ (if a ≤ x then 2^n else leaves s n b) := by
      by_cases h : a ≤ x
      · exact ⟨∅, fun _ => 1, by simp, fun _ _ => zero_lt_one, by simpa [h] using hi'⟩
      · obtain ⟨H, p, hH, hp, hp'⟩ :=
          ih b (sub_pos.mpr (lt_of_not_ge h)) i (hh.resolve_left h)
            (insert a (insert c F)) (by simp [hba.ne, (hba.trans hca).ne, hxf])
        exact ⟨H, p, hH, hp, by simpa [h] using hp'⟩
    obtain ⟨H, p, hH, hp, hp'⟩ := hHead
    have haH : a ∉ H := fun h => Finset.disjoint_left.mp hH h (by simp)
    have hcH : c ∉ H := fun h => Finset.disjoint_left.mp hH h (by simp)
    obtain ⟨T, q, hT, hq, hq'⟩ :=
      ih c hcpos (j-i) ht (insert a (F ∪ H)) (by simp [hca.ne', htf, hcH])
    have haT : a ∉ T := fun h => Finset.disjoint_left.mp hT h (by simp)
    let r : ℝ → ℝ := fun d => if d = a then x else if d ∈ H then p d else q d
    refine ⟨insert a (H ∪ T), r, Finset.disjoint_left.mpr ?_, ?_, ?_⟩
    · intro d hd hf
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hF hf
      · rcases Finset.mem_union.mp hd with hd | hd
        · exact Finset.disjoint_left.mp hH hd (by simp [hf])
        · exact Finset.disjoint_left.mp hT hd (by simp [hf])
    · intro d hd
      dsimp [r]
      split
      · exact hx
      · split
        · exact hp d hd
        · exact hq d hd
    · intro s hs
      have hra : s a = x := by simpa [r] using hs a (by simp)
      have hsH : ∀ d ∈ H, s d = p d := by
        intro d hd
        have hda : d ≠ a := by rintro rfl; exact haH hd
        simpa [r, hda, hd] using hs d (by simp [hd])
      have hsT : ∀ d ∈ T, s d = q d := by
        intro d hd
        have hda : d ≠ a := by rintro rfl; exact haT hd
        have hdH : d ∉ H := fun h => Finset.disjoint_left.mp hT hd (by simp [h])
        simpa [r, hda, hdH] using hs d (by simp [hd])
      have A := hp' s hsH
      have B := hq' s hsT
      rw [leaves, hra, if_neg (not_le.mpr hx')]
      change j ≤ (if a ≤ x then 2^n else leaves s n b) + leaves s n c
      omega

lemma row_upper (s : ℝ → ℝ) (hs : Admissible s) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    winBy s n a ≤ tableValue n a := by
  classical
  rw [leaves_win, tableValue]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : leaves s n a ≤
      ((Finset.range (2^n)).filter (fun i => below a (threshold n (i+1)))).card := by
    rw [← Finset.card_range (leaves s n a)]
    apply Finset.card_le_card
    intro i hi
    have h := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h.trans_le (leaves_bound _ _ _)),
      leaves_upper s hs n a ha (i+1) (by omega)⟩
  exact_mod_cast hc

lemma row_realized (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ → ℝ, Admissible s ∧ tableValue n a ≤ winBy s n a := by
  classical
  let B := (Finset.range (2^n)).filter (fun i => below a (threshold n (i+1)))
  change ∃ s : ℝ → ℝ, Admissible s ∧ (B.card : ℝ) / 2^n ≤ winBy s n a
  by_cases hB : B.Nonempty
  · let m := B.max' hB
    have hm : m ∈ B := Finset.max'_mem B hB
    have hb := (Finset.mem_filter.mp hm).2
    have hcard : B.card ≤ m+1 := by
      rw [← Finset.card_range (m+1)]
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' B i hi))
    obtain ⟨F, s, _, hs, hs'⟩ := leaves_lower n a ha (m+1) hb ∅ (by simp)
    refine ⟨s, hs, ?_⟩
    rw [leaves_win]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hcard.trans (hs' s (fun _ _ => rfl))
  · refine ⟨fun _ => 1, fun _ _ => zero_lt_one, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty, Nat.cast_zero, zero_div, leaves_win]
    positivity

lemma win_le_one (s : ℝ → ℝ) (n : ℕ) (a : ℝ) : winBy s n a ≤ 1 := by
  rw [leaves_win]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  change (leaves s n a : ℝ) ≤ (2 : ℝ)^n
  exact_mod_cast leaves_bound s n a

lemma policy_bdd (s : ℝ → ℝ) (a : ℝ) : BddAbove (Set.range fun n => winBy s n a) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact win_le_one s n a

end Coin331250

open Coin331250

theorem OMA.solution : type_of% @OMA.S_mo_331250.main := by
  intro a ha
  have htable : BddAbove (Set.range fun n => tableValue n a) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨s, _, hs⟩ := row_realized n ha
    exact hs.trans (win_le_one s n a)
  have hgame : BddAbove {p | ∃ s, Admissible s ∧ p = policyValue s a} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, _, rfl⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    exact win_le_one s n a
  apply le_antisymm
  · apply csSup_le
    · exact ⟨policyValue (fun _ => 1) a, fun _ => 1, fun _ _ => zero_lt_one, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨n, rfl⟩
      exact (row_upper s hs n ha).trans (le_csSup htable ⟨n, rfl⟩)
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    obtain ⟨s, hs, h⟩ := row_realized n ha
    exact h.trans ((le_csSup (policy_bdd s a) ⟨n, rfl⟩).trans
      (le_csSup hgame ⟨s, hs, rfl⟩))
