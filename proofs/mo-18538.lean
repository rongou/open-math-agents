import OMAStatements.S_mo_18538

namespace OMA.P_mo_18538

open OMA.S_mo_18538

private lemma finrank_pos_of_ne_bot {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {W : Submodule K V} (hW : W ≠ ⊥) :
    0 < Module.finrank K W := by
  by_contra h
  have hz : Module.finrank K W = 0 := Nat.eq_zero_of_not_pos h
  exact hW (Submodule.finrank_eq_zero.mp hz)

private lemma finrank_top_eq {K V : Type} [Field K] [AddCommGroup V] [Module K V] :
    Module.finrank K (⊤ : Submodule K V) = Module.finrank K V :=
  finrank_top K V

private lemma subFil_top {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : ℚ → Submodule K V) : subFil (⊤ : Submodule K V) F = F := by
  funext q
  exact top_inf_eq (F q)

private lemma filDeg_shift {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : ℚ → Submodule K V) (c : ℚ) :
    ∀ (q : ℚ) (qs : List ℚ),
      filDeg (shiftFil c F) ((q :: qs).map (· + c)) =
        filDeg F (q :: qs) + c * (Module.finrank K (F q) : ℚ)
  | q, [] => by
      simp only [List.map, filDeg]
      have hq : shiftFil c F (q + c) = F q := by simp [shiftFil]
      rw [hq, add_mul]
  | q, q' :: qs => by
      have ih := filDeg_shift F c q' qs
      simp only [List.map_cons, filDeg] at ih ⊢
      have hq : shiftFil c F (q + c) = F q := by simp [shiftFil]
      have hq' : shiftFil c F (q' + c) = F q' := by simp [shiftFil]
      rw [ih, hq, hq']
      linarith

private lemma multiSlope_shift_single {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (F : ℚ → Submodule K V) (qs : List ℚ) (c : ℚ)
    (hqs : qs ≠ []) (hF : IsValidFil F qs) {W : Submodule K V} (hW : W ≠ ⊥) :
    multiSlope W [shiftFil c F] (qs.map (· + c)) = multiSlope W [F] qs + c := by
  cases qs with
  | nil => exact absurd rfl hqs
  | cons q t =>
      have htop : F q = ⊤ := hF.2.2 q rfl
      have hWpos : (0 : ℚ) < (Module.finrank K W : ℚ) :=
        Nat.cast_pos.mpr (finrank_pos_of_ne_bot hW)
      have hWne : (Module.finrank K W : ℚ) ≠ 0 := ne_of_gt hWpos
      have hsub : subFil W (shiftFil c F) = shiftFil c (subFil W F) := rfl
      simp only [multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, hsub]
      have hshift := filDeg_shift (subFil W F) c q t
      simp only [List.map_cons] at hshift
      rw [hshift]
      have hWq : subFil W F q = W := by
        simp only [subFil, htop, inf_top_eq]
      rw [hWq, add_div, mul_div_cancel_right₀ c hWne]

private lemma part1_shift {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (F : ℚ → Submodule K V) (qs : List ℚ) (c : ℚ)
    (hV : 0 < Module.finrank K V) (hqs : qs ≠ []) (hF : IsValidFil F qs) :
    multiSlope ⊤ [shiftFil c F] (qs.map (· + c)) = multiSlope ⊤ [F] qs + c ∧
    (IsSemistable [shiftFil c F] (qs.map (· + c)) ↔ IsSemistable [F] qs) := by
  have htop_ne : (⊤ : Submodule K V) ≠ ⊥ := by
    intro h
    have hz : Module.finrank K V = 0 := by
      rw [← finrank_top_eq (K := K) (V := V), h]
      exact finrank_bot K V
    omega
  refine ⟨multiSlope_shift_single F qs c hqs hF htop_ne, ?_⟩
  constructor
  · intro hss W hW
    have h1 := hss W hW
    rw [multiSlope_shift_single F qs c hqs hF hW,
      multiSlope_shift_single F qs c hqs hF htop_ne] at h1
    exact le_of_add_le_add_right h1
  · intro hss W hW
    rw [multiSlope_shift_single F qs c hqs hF hW,
      multiSlope_shift_single F qs c hqs hF htop_ne]
    linarith [hss W hW]

private lemma exists_max_nonzero {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : ℚ → Submodule K V) :
    ∀ (l : List ℚ), l.Pairwise (· < ·) → (∃ q ∈ l, F q ≠ ⊥) →
      ∃ q0 ∈ l, F q0 ≠ ⊥ ∧ ∀ q ∈ l, q0 < q → F q = ⊥
  | [], _, ⟨_, hmem, _⟩ => nomatch hmem
  | [a], _, ⟨q, hmem, hne⟩ => by
      have hqa : q = a := List.mem_singleton.mp hmem
      subst hqa
      refine ⟨q, List.mem_singleton_self q, hne, ?_⟩
      intro r hr hlt
      have hra : r = q := List.mem_singleton.mp hr
      exact absurd (hra ▸ hlt) (lt_irrefl q)
  | a :: b :: t, hpw, hex => by
      have hpw_tail : (b :: t).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      by_cases htail : ∃ q ∈ b :: t, F q ≠ ⊥
      · rcases exists_max_nonzero F (b :: t) hpw_tail htail with ⟨q0, hmem, hne, hmax⟩
        refine ⟨q0, List.mem_cons_of_mem a hmem, hne, ?_⟩
        intro q hq hlt
        rcases List.mem_cons.mp hq with rfl | hqt
        · have haq0 : q < q0 := (List.pairwise_cons.mp hpw).1 q0 hmem
          exact absurd (lt_trans haq0 hlt) (lt_irrefl q)
        · exact hmax q hqt hlt
      · push Not at htail
        have ha : F a ≠ ⊥ := by
          rcases hex with ⟨q, hq, hne⟩
          rcases List.mem_cons.mp hq with rfl | hqt
          · exact hne
          · exact absurd (htail q hqt) hne
        refine ⟨a, List.mem_cons_self, ha, ?_⟩
        intro q hq hlt
        rcases List.mem_cons.mp hq with rfl | hqt
        · exact absurd hlt (lt_irrefl q)
        · exact htail q hqt

private lemma filDeg_eq_zero_of_all_bot {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : ℚ → Submodule K V) :
    ∀ (l : List ℚ), (∀ q ∈ l, F q = ⊥) → filDeg F l = 0
  | [], _ => rfl
  | [a], h => by
      simp only [filDeg]
      rw [h a List.mem_cons_self, finrank_bot, Nat.cast_zero, mul_zero]
  | a :: b :: t, h => by
      have ih := filDeg_eq_zero_of_all_bot F (b :: t) (fun q hq => h q (List.mem_cons_of_mem a hq))
      simp only [filDeg]
      rw [h a List.mem_cons_self, h b (List.mem_cons_of_mem a List.mem_cons_self),
        finrank_bot, Nat.cast_zero, sub_self, mul_zero, zero_add, ih]

private lemma filDeg_sub_max {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : ℚ → Submodule K V) (hanti : ∀ i j : ℚ, i ≤ j → F j ≤ F i) (q0 : ℚ) :
    ∀ (l : List ℚ), l.Pairwise (· < ·) → q0 ∈ l →
      (∀ q ∈ l, q0 < q → F q = ⊥) →
      filDeg (subFil (F q0) F) l = q0 * (Module.finrank K (F q0) : ℚ)
  | [], _, hmem, _ => nomatch hmem
  | [a], _, hmem, _ => by
      have hqa : q0 = a := List.mem_singleton.mp hmem
      subst hqa
      simp only [filDeg]
      have hq0 : subFil (F q0) F q0 = F q0 := inf_idem _
      rw [hq0]
  | a :: b :: t, hpw, hmem, hmax => by
      have hpw_cons := List.pairwise_cons.mp hpw
      rcases List.mem_cons.mp hmem with rfl | htail
      · have hall : ∀ q ∈ b :: t, subFil (F q0) F q = ⊥ := by
          intro q hq
          have hlt : q0 < q := hpw_cons.1 q hq
          simp only [subFil, hmax q (List.mem_cons_of_mem q0 hq) hlt, inf_bot_eq]
        have hb : subFil (F q0) F b = ⊥ := hall b List.mem_cons_self
        have hrest := filDeg_eq_zero_of_all_bot (subFil (F q0) F) (b :: t) hall
        simp only [filDeg]
        have hq0_eq : subFil (F q0) F q0 = F q0 := inf_idem _
        rw [hq0_eq, hb, finrank_bot, Nat.cast_zero, sub_zero, hrest, add_zero]
      · have hab : a < b := hpw_cons.1 b List.mem_cons_self
        have hbq0 : b ≤ q0 := by
          rcases List.mem_cons.mp htail with rfl | ht
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hpw_cons.2).1 q0 ht)
        have haq0 : a ≤ q0 := le_of_lt (lt_of_lt_of_le hab hbq0)
        have hFa : subFil (F q0) F a = F q0 := inf_eq_left.mpr (hanti a q0 haq0)
        have hFb : subFil (F q0) F b = F q0 := inf_eq_left.mpr (hanti b q0 hbq0)
        have ih := filDeg_sub_max F hanti q0 (b :: t) hpw_cons.2 htail
          (fun q hq hlt => hmax q (List.mem_cons_of_mem a hq) hlt)
        simp only [filDeg]
        rw [hFa, hFb, sub_self, mul_zero, zero_add, ih]

private lemma filDeg_le_max_and_eq {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V]
    (F : ℚ → Submodule K V) (hanti : ∀ i j : ℚ, i ≤ j → F j ≤ F i) (q0 : ℚ) :
    ∀ (a : ℚ) (t : List ℚ), (a :: t).Pairwise (· < ·) → a ≤ q0 →
      (∀ q ∈ a :: t, q0 < q → F q = ⊥) →
      filDeg F (a :: t) ≤ q0 * (Module.finrank K (F a) : ℚ) ∧
      (filDeg F (a :: t) = q0 * (Module.finrank K (F a) : ℚ) →
        ∀ q ∈ a :: t, q ≤ q0 → Module.finrank K (F q) = Module.finrank K (F a))
  | a, [], _, haq0, _ => by
      refine ⟨?_, ?_⟩
      · simp only [filDeg]
        exact mul_le_mul_of_nonneg_right haq0 (Nat.cast_nonneg _)
      · intro _ q hq _
        have hqa : q = a := List.mem_singleton.mp hq
        rw [hqa]
  | a, b :: t, hpw, haq0, hmax => by
      have hpw_cons := List.pairwise_cons.mp hpw
      have hab : a < b := hpw_cons.1 b List.mem_cons_self
      by_cases hbq0 : b ≤ q0
      · have ha_lt : a < q0 := lt_of_lt_of_le hab hbq0
        have hle_dim : (Module.finrank K (F b) : ℚ) ≤ (Module.finrank K (F a) : ℚ) :=
          Nat.cast_le.mpr (Submodule.finrank_mono (hanti a b (le_of_lt hab)))
        have hdiff_nn : (0 : ℚ) ≤ (Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ) :=
          sub_nonneg.mpr hle_dim
        have ih := filDeg_le_max_and_eq F hanti q0 b t hpw_cons.2 hbq0
          (fun q hq hlt => hmax q (List.mem_cons_of_mem a hq) hlt)
        have h1 : a * ((Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ)) ≤
            q0 * ((Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ)) :=
          mul_le_mul_of_nonneg_right (le_of_lt ha_lt) hdiff_nn
        have hcomb : q0 * ((Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ)) +
            q0 * (Module.finrank K (F b) : ℚ) = q0 * (Module.finrank K (F a) : ℚ) := by
          rw [← mul_add, sub_add_cancel]
        refine ⟨?_, ?_⟩
        · simp only [filDeg]
          calc
            a * ((Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ)) +
                filDeg F (b :: t)
                ≤ q0 * ((Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ)) +
                    q0 * (Module.finrank K (F b) : ℚ) := add_le_add h1 ih.1
            _ = q0 * (Module.finrank K (F a) : ℚ) := hcomb
        · intro heq q hq hqq0
          simp only [filDeg] at heq
          have h1_eq : a * ((Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ)) =
              q0 * ((Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ)) := by
            by_contra hne
            have hlt1 : a * ((Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ)) <
                q0 * ((Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ)) :=
              lt_of_le_of_ne h1 hne
            have hlt2 := add_lt_add_of_lt_of_le hlt1 ih.1
            rw [hcomb, heq] at hlt2
            exact lt_irrefl _ hlt2
          have hdiff_zero : (Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ) = 0 := by
            by_contra hdnz
            have hdp : (0 : ℚ) < (Module.finrank K (F a) : ℚ) - (Module.finrank K (F b) : ℚ) :=
              lt_of_le_of_ne hdiff_nn (Ne.symm hdnz)
            have hlt1 := mul_lt_mul_of_pos_right ha_lt hdp
            exact ne_of_lt hlt1 h1_eq
          have hdim_ab : Module.finrank K (F b) = Module.finrank K (F a) :=
            Nat.cast_injective (sub_eq_zero.mp hdiff_zero).symm
          have hih_eq : filDeg F (b :: t) = q0 * (Module.finrank K (F b) : ℚ) := by
            rw [hdiff_zero, mul_zero, zero_add] at heq
            rw [heq, hdim_ab]
          rcases List.mem_cons.mp hq with rfl | hqt
          · rfl
          · rw [ih.2 hih_eq q hqt hqq0, hdim_ab]
      · have hq0b : q0 < b := lt_of_not_ge hbq0
        have hall : ∀ q ∈ b :: t, F q = ⊥ := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hqt
          · exact hmax q (List.mem_cons_of_mem a List.mem_cons_self) hq0b
          · have hbq : b < q := (List.pairwise_cons.mp hpw_cons.2).1 q hqt
            exact hmax q (List.mem_cons_of_mem a hq) (lt_trans hq0b hbq)
        have hFb : F b = ⊥ := hall b List.mem_cons_self
        have hrest := filDeg_eq_zero_of_all_bot F (b :: t) hall
        refine ⟨?_, ?_⟩
        · simp only [filDeg]
          rw [hFb, finrank_bot, Nat.cast_zero, sub_zero, hrest, add_zero]
          exact mul_le_mul_of_nonneg_right haq0 (Nat.cast_nonneg _)
        · intro _ q hq hqq0
          rcases List.mem_cons.mp hq with rfl | hqt
          · rfl
          · rcases List.mem_cons.mp hqt with rfl | hqt'
            · exact absurd (lt_of_le_of_lt hqq0 hq0b) (lt_irrefl _)
            · have hbq : b < q := (List.pairwise_cons.mp hpw_cons.2).1 q hqt'
              exact absurd (lt_of_le_of_lt hqq0 (lt_trans hq0b hbq)) (lt_irrefl _)

private lemma part2_single_collapse {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (F : ℚ → Submodule K V) (qs : List ℚ)
    (hV : 0 < Module.finrank K V) (hqs : qs ≠ []) (hF : IsValidFil F qs)
    (hss : IsSemistable [F] qs) :
    ∃ q0 : ℚ, q0 ∈ qs ∧ multiSlope ⊤ [F] qs = q0 ∧
      (∀ q ∈ qs, q ≤ q0 → F q = ⊤) ∧
      (∀ q ∈ qs, q0 < q → F q = ⊥) := by
  cases qs with
  | nil => exact absurd rfl hqs
  | cons a t =>
      have ha_top : F a = ⊤ := hF.2.2 a rfl
      have htop_ne : (⊤ : Submodule K V) ≠ ⊥ := by
        intro h
        have hz : Module.finrank K V = 0 := by
          rw [← finrank_top_eq (K := K) (V := V), h]
          exact finrank_bot K V
        omega
      have hex : ∃ q ∈ a :: t, F q ≠ ⊥ := ⟨a, List.mem_cons_self, by rw [ha_top]; exact htop_ne⟩
      rcases exists_max_nonzero F (a :: t) hF.1 hex with ⟨q0, hq0_mem, hq0_ne, hq0_max⟩
      have haq0 : a ≤ q0 := by
        rcases List.mem_cons.mp hq0_mem with rfl | ht
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hF.1).1 q0 ht)
      have hW_slope : multiSlope (F q0) [F] (a :: t) = q0 := by
        simp only [multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]
        rw [filDeg_sub_max F hF.2.1 q0 (a :: t) hF.1 hq0_mem hq0_max]
        have hpos : (Module.finrank K (F q0) : ℚ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (finrank_pos_of_ne_bot hq0_ne))
        exact mul_div_cancel_right₀ q0 hpos
      have hVpos : (0 : ℚ) < (Module.finrank K (⊤ : Submodule K V) : ℚ) := by
        rw [finrank_top_eq]
        exact Nat.cast_pos.mpr hV
      have hVne : (Module.finrank K (⊤ : Submodule K V) : ℚ) ≠ 0 := ne_of_gt hVpos
      have hbd := filDeg_le_max_and_eq F hF.2.1 q0 a t hF.1 haq0 hq0_max
      have htop_le : multiSlope ⊤ [F] (a :: t) ≤ q0 := by
        simp only [multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, subFil_top]
        rw [div_le_iff₀ hVpos, ← ha_top]
        exact hbd.1
      have hq0_le : q0 ≤ multiSlope ⊤ [F] (a :: t) := by
        rw [← hW_slope]
        exact hss (F q0) hq0_ne
      have hslope_eq : multiSlope ⊤ [F] (a :: t) = q0 := le_antisymm htop_le hq0_le
      have hdeg_eq : filDeg F (a :: t) = q0 * (Module.finrank K (F a) : ℚ) := by
        have h1 := hslope_eq
        simp only [multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, subFil_top] at h1
        rw [div_eq_iff hVne, ← ha_top] at h1
        exact h1
      refine ⟨q0, hq0_mem, hslope_eq, ?_, hq0_max⟩
      intro q hq hqq0
      have hdim := hbd.2 hdeg_eq q hq hqq0
      rw [ha_top, finrank_top_eq] at hdim
      exact Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top_eq]; exact hdim)

private def degFun (d : ℚ → ℚ) : List ℚ → ℚ
  | [] => 0
  | [q] => q * d q
  | q :: q' :: t => q * (d q - d q') + degFun d (q' :: t)

private def sbpSum (d : ℚ → ℚ) : ℚ → List ℚ → ℚ
  | _, [] => 0
  | prev, q :: t => (q - prev) * d q + sbpSum d q t

private lemma filDeg_eq_degFun {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : ℚ → Submodule K V) :
    ∀ l : List ℚ, filDeg F l = degFun (fun q => (Module.finrank K (F q) : ℚ)) l
  | [] => rfl
  | [_] => rfl
  | q :: q' :: t => by
      simp only [filDeg, degFun, filDeg_eq_degFun F (q' :: t)]

private lemma degFun_eq_sbp (d : ℚ → ℚ) :
    ∀ (q : ℚ) (t : List ℚ), degFun d (q :: t) = q * d q + sbpSum d q t
  | q, [] => by simp only [degFun, sbpSum, add_zero]
  | q, q' :: t => by
      have ih := degFun_eq_sbp d q' t
      simp only [degFun, sbpSum, ih]
      linarith

private lemma sbpSum_le_add (a b c : ℚ → ℚ) :
    ∀ (prev : ℚ) (t : List ℚ), (prev :: t).Pairwise (· < ·) →
      (∀ q ∈ t, a q ≤ b q + c q) →
      sbpSum a prev t ≤ sbpSum b prev t + sbpSum c prev t
  | _, [], _, _ => by simp only [sbpSum, add_zero, le_rfl]
  | prev, q :: t, hpw, hle => by
      have hpw_cons := List.pairwise_cons.mp hpw
      have hlt : prev < q := hpw_cons.1 q List.mem_cons_self
      have hnn : (0 : ℚ) ≤ q - prev := sub_nonneg.mpr (le_of_lt hlt)
      have hstep : (q - prev) * a q ≤ (q - prev) * b q + (q - prev) * c q := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hle q List.mem_cons_self) hnn
      have ih := sbpSum_le_add a b c q t hpw_cons.2 (fun x hx => hle x (List.mem_cons_of_mem q hx))
      simp only [sbpSum]
      calc
        (q - prev) * a q + sbpSum a q t
            ≤ ((q - prev) * b q + (q - prev) * c q) + (sbpSum b q t + sbpSum c q t) :=
              add_le_add hstep ih
        _ = ((q - prev) * b q + sbpSum b q t) + ((q - prev) * c q + sbpSum c q t) := by
              rw [add_assoc, add_left_comm ((q - prev) * c q), ← add_assoc]

private lemma finrank_sub_le_ker_add_range {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (T : V →ₗ[K] W) (P : Submodule K V) (Q : Submodule K W)
    (hmap : Submodule.map T P ≤ Q) :
    Module.finrank K P ≤
      Module.finrank K (LinearMap.ker T ⊓ P : Submodule K V) +
        Module.finrank K (LinearMap.range T ⊓ Q : Submodule K W) := by
  let f : P →ₗ[K] W := T.domRestrict P
  have hrn : Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K P := LinearMap.finrank_range_add_finrank_ker f
  have hrg_le : LinearMap.range f ≤ LinearMap.range T ⊓ Q := by
    intro y hy
    rcases hy with ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨x, rfl⟩, hmap ⟨x, hx, rfl⟩⟩
  have hrg : Module.finrank K (LinearMap.range f) ≤
      Module.finrank K (LinearMap.range T ⊓ Q : Submodule K W) :=
    Submodule.finrank_mono hrg_le
  have hker_le : Submodule.map P.subtype (LinearMap.ker f) ≤ LinearMap.ker T ⊓ P := by
    rintro x ⟨⟨y, hy⟩, hyk, rfl⟩
    exact ⟨hyk, hy⟩
  have hmap_eq : Submodule.map P.subtype (LinearMap.ker f) =
      LinearMap.range (P.subtype.domRestrict (LinearMap.ker f)) := by
    ext x
    simp
  have hker_eq : Module.finrank K (Submodule.map P.subtype (LinearMap.ker f)) =
      Module.finrank K (LinearMap.ker f) := by
    rw [hmap_eq]
    exact (LinearEquiv.ofInjective (P.subtype.domRestrict (LinearMap.ker f))
      (fun ⟨a, _⟩ ⟨b, _⟩ hab => Subtype.ext (P.injective_subtype hab))).finrank_eq.symm
  have hker : Module.finrank K (LinearMap.ker f) ≤
      Module.finrank K (LinearMap.ker T ⊓ P : Submodule K V) := by
    rw [← hker_eq]
    exact Submodule.finrank_mono hker_le
  omega

private lemma filDeg_le_ker_add_range {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (T : V →ₗ[K] W) (F : ℚ → Submodule K V) (G : ℚ → Submodule K W)
    (qs : List ℚ) (hqs : qs ≠ [])
    (hF : IsValidFil F qs) (hG : IsValidFil G qs)
    (hmap : ∀ q : ℚ, Submodule.map T (F q) ≤ G q) :
    filDeg F qs ≤
      filDeg (subFil (LinearMap.ker T) F) qs + filDeg (subFil (LinearMap.range T) G) qs := by
  cases qs with
  | nil => exact absurd rfl hqs
  | cons q t =>
      rw [filDeg_eq_degFun, filDeg_eq_degFun, filDeg_eq_degFun,
        degFun_eq_sbp, degFun_eq_sbp, degFun_eq_sbp]
      have hFq : F q = ⊤ := hF.2.2 q rfl
      have hGq : G q = ⊤ := hG.2.2 q rfl
      have hkerq : subFil (LinearMap.ker T) F q = LinearMap.ker T := by
        simp only [subFil, hFq, inf_top_eq]
      have hrgq : subFil (LinearMap.range T) G q = LinearMap.range T := by
        simp only [subFil, hGq, inf_top_eq]
      have hhead : (Module.finrank K (F q) : ℚ) =
          (Module.finrank K (subFil (LinearMap.ker T) F q) : ℚ) +
            (Module.finrank K (subFil (LinearMap.range T) G q) : ℚ) := by
        rw [hFq, hkerq, hrgq, finrank_top_eq, ← Nat.cast_add, add_comm,
          LinearMap.finrank_range_add_finrank_ker T]
      have htail : ∀ x ∈ t, (Module.finrank K (F x) : ℚ) ≤
          (Module.finrank K (subFil (LinearMap.ker T) F x) : ℚ) +
            (Module.finrank K (subFil (LinearMap.range T) G x) : ℚ) := by
        intro x _
        rw [← Nat.cast_add]
        exact Nat.cast_le.mpr (finrank_sub_le_ker_add_range T (F x) (G x) (hmap x))
      have hsbp := sbpSum_le_add
        (fun x => (Module.finrank K (F x) : ℚ))
        (fun x => (Module.finrank K (subFil (LinearMap.ker T) F x) : ℚ))
        (fun x => (Module.finrank K (subFil (LinearMap.range T) G x) : ℚ))
        q t hF.1 htail
      rw [hhead, mul_add]
      linarith

private lemma multiDeg_le_ker_add_range {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (T : V →ₗ[K] W) (qs : List ℚ) (hqs : qs ≠ []) :
    ∀ (Fs : List (ℚ → Submodule K V)) (Gs : List (ℚ → Submodule K W)),
      (∀ F ∈ Fs, IsValidFil F qs) → (∀ G ∈ Gs, IsValidFil G qs) →
      List.Forall₂ (fun F G => ∀ q : ℚ, Submodule.map T (F q) ≤ G q) Fs Gs →
      multiDeg Fs qs ≤
        multiDeg (Fs.map (subFil (LinearMap.ker T))) qs +
          multiDeg (Gs.map (subFil (LinearMap.range T))) qs
  | [], [], _, _, .nil => by simp only [multiDeg, List.map_nil, List.sum_nil, add_zero, le_rfl]
  | F :: Fs, G :: Gs, hFs, hGs, .cons hFG htail => by
      have h1 := filDeg_le_ker_add_range T F G qs hqs
        (hFs F List.mem_cons_self) (hGs G List.mem_cons_self) hFG
      have h2 := multiDeg_le_ker_add_range T qs hqs Fs Gs
        (fun x hx => hFs x (List.mem_cons_of_mem F hx))
        (fun x hx => hGs x (List.mem_cons_of_mem G hx)) htail
      simp only [multiDeg, List.map_cons, List.sum_cons] at h2 ⊢
      calc
        filDeg F qs + (Fs.map (fun f => filDeg f qs)).sum
            ≤ (filDeg (subFil (LinearMap.ker T) F) qs + filDeg (subFil (LinearMap.range T) G) qs) +
                ((Fs.map (subFil (LinearMap.ker T))).map (fun f => filDeg f qs)).sum +
                ((Gs.map (subFil (LinearMap.range T))).map (fun f => filDeg f qs)).sum := by
              rw [add_assoc]
              exact add_le_add h1 h2
        _ = (filDeg (subFil (LinearMap.ker T) F) qs +
                ((Fs.map (subFil (LinearMap.ker T))).map (fun f => filDeg f qs)).sum) +
              (filDeg (subFil (LinearMap.range T) G) qs +
                ((Gs.map (subFil (LinearMap.range T))).map (fun f => filDeg f qs)).sum) := by
              rw [add_assoc, add_assoc, add_left_comm (filDeg (subFil (LinearMap.range T) G) qs),
                ← add_assoc, ← add_assoc]

private lemma multiDeg_bot {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (qs : List ℚ) :
    ∀ Fs : List (ℚ → Submodule K V),
      multiDeg (Fs.map (subFil (⊥ : Submodule K V))) qs = 0
  | [] => rfl
  | F :: Fs => by
      have h1 : filDeg (subFil (⊥ : Submodule K V) F) qs = 0 :=
        filDeg_eq_zero_of_all_bot _ qs (fun q _ => bot_inf_eq (F q))
      have ih := multiDeg_bot qs Fs
      simp only [multiDeg, List.map_cons, List.sum_cons] at ih ⊢
      rw [h1, zero_add, ih]

private lemma multiDeg_top_eq {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (Fs : List (ℚ → Submodule K V)) (qs : List ℚ) :
    multiDeg (Fs.map (subFil (⊤ : Submodule K V))) qs = multiDeg Fs qs := by
  have hmap : Fs.map (subFil (⊤ : Submodule K V)) = Fs := by
    induction Fs with
    | nil => rfl
    | cons F t ih => simp only [List.map_cons, subFil_top, ih]
  rw [hmap]

private lemma multiDeg_le_slope_mul {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (Fs : List (ℚ → Submodule K V)) (qs : List ℚ)
    (hss : IsSemistable Fs qs) (U : Submodule K V) :
    multiDeg (Fs.map (subFil U)) qs ≤ multiSlope ⊤ Fs qs * (Module.finrank K U : ℚ) := by
  by_cases hU : U = ⊥
  · subst hU
    rw [multiDeg_bot, finrank_bot, Nat.cast_zero, mul_zero]
  · have hpos : (0 : ℚ) < (Module.finrank K U : ℚ) :=
      Nat.cast_pos.mpr (finrank_pos_of_ne_bot hU)
    exact (div_le_iff₀ hpos).mp (hss U hU)

private lemma part3_abelian {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (Fs : List (ℚ → Submodule K V)) (Gs : List (ℚ → Submodule K W)) (qs : List ℚ)
    (T : V →ₗ[K] W)
    (hV : 0 < Module.finrank K V) (_hW : 0 < Module.finrank K W) (hqs : qs ≠ [])
    (hFs : ∀ F ∈ Fs, IsValidFil F qs) (hGs : ∀ G ∈ Gs, IsValidFil G qs)
    (hmap : List.Forall₂ (fun F G => ∀ q : ℚ, Submodule.map T (F q) ≤ G q) Fs Gs)
    (hssV : IsSemistable Fs qs) (hssW : IsSemistable Gs qs) :
    (multiSlope ⊤ Gs qs < multiSlope ⊤ Fs qs → T = 0) ∧
    (multiSlope ⊤ Fs qs = 0 → multiSlope ⊤ Gs qs = 0 →
      (LinearMap.ker T ≠ ⊥ → multiSlope (LinearMap.ker T) Fs qs = 0) ∧
      (LinearMap.range T ≠ ⊥ → multiSlope (LinearMap.range T) Gs qs = 0)) := by
  have hmain := multiDeg_le_ker_add_range T qs hqs Fs Gs hFs hGs hmap
  have hVpos : (0 : ℚ) < (Module.finrank K V : ℚ) := Nat.cast_pos.mpr hV
  have hVtop : multiDeg Fs qs = multiSlope ⊤ Fs qs * (Module.finrank K V : ℚ) := by
    have hne : (Module.finrank K (⊤ : Submodule K V) : ℚ) ≠ 0 := by
      rw [finrank_top_eq]
      exact ne_of_gt hVpos
    have h1 : multiSlope ⊤ Fs qs = multiDeg Fs qs / (Module.finrank K (⊤ : Submodule K V) : ℚ) := by
      simp only [multiSlope, multiDeg_top_eq]
    rw [h1, div_mul_eq_mul_div, finrank_top_eq, mul_div_cancel_right₀ _ (ne_of_gt hVpos)]
  have hker_le := multiDeg_le_slope_mul Fs qs hssV (LinearMap.ker T)
  have hrg_le := multiDeg_le_slope_mul Gs qs hssW (LinearMap.range T)
  refine ⟨?_, ?_⟩
  · intro hlt
    by_contra hT
    have hrg_ne : LinearMap.range T ≠ ⊥ := by
      intro hbot
      apply hT
      ext x
      have hx : T x ∈ (⊥ : Submodule K W) := hbot ▸ LinearMap.mem_range_self T x
      exact hx
    have hrg_pos : (0 : ℚ) < (Module.finrank K (LinearMap.range T) : ℚ) :=
      Nat.cast_pos.mpr (finrank_pos_of_ne_bot hrg_ne)
    have hstrict : multiDeg (Gs.map (subFil (LinearMap.range T))) qs <
        multiSlope ⊤ Fs qs * (Module.finrank K (LinearMap.range T) : ℚ) :=
      lt_of_le_of_lt hrg_le (mul_lt_mul_of_pos_right hlt hrg_pos)
    have hsum_lt : multiDeg Fs qs <
        multiSlope ⊤ Fs qs * (Module.finrank K (LinearMap.ker T) : ℚ) +
          multiSlope ⊤ Fs qs * (Module.finrank K (LinearMap.range T) : ℚ) :=
      lt_of_le_of_lt hmain (add_lt_add_of_le_of_lt hker_le hstrict)
    rw [← mul_add, ← Nat.cast_add, add_comm, LinearMap.finrank_range_add_finrank_ker T,
      ← hVtop] at hsum_lt
    exact lt_irrefl _ hsum_lt
  · intro hV0 hW0
    rw [hV0, zero_mul] at hVtop hker_le
    rw [hW0, zero_mul] at hrg_le
    rw [hVtop] at hmain
    have hker_eq : multiDeg (Fs.map (subFil (LinearMap.ker T))) qs = 0 := by linarith
    have hrg_eq : multiDeg (Gs.map (subFil (LinearMap.range T))) qs = 0 := by linarith
    refine ⟨?_, ?_⟩
    · intro _
      simp only [multiSlope, hker_eq, zero_div]
    · intro _
      simp only [multiSlope, hrg_eq, zero_div]

private lemma finrank_fin2 (K : Type) [Field K] :
    Module.finrank K (Fin 2 → K) = 2 :=
  Module.finrank_fin_fun K

private lemma finrank_line1 (K : Type) [Field K] :
    Module.finrank K (line1 K) = 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (1 : Fin 2))
  have hsurj : LinearMap.range (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (1 : Fin 2)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    exact ⟨fun i => if i = 1 then c else 0, by simp⟩
  rw [hsurj, finrank_top_eq, Module.finrank_self, finrank_fin2] at hrn
  change Module.finrank K (LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (1 : Fin 2))) = 1
  omega

private lemma finrank_line2 (K : Type) [Field K] :
    Module.finrank K (line2 K) = 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (0 : Fin 2))
  have hsurj : LinearMap.range (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (0 : Fin 2)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    exact ⟨fun i => if i = 0 then c else 0, by simp⟩
  rw [hsurj, finrank_top_eq, Module.finrank_self, finrank_fin2] at hrn
  change Module.finrank K (LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (0 : Fin 2))) = 1
  omega

private lemma finrank_line3 (K : Type) [Field K] :
    Module.finrank K (line3 K) = 1 := by
  let f : (Fin 2 → K) →ₗ[K] K :=
    LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (0 : Fin 2) -
      LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) (1 : Fin 2)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hsurj : LinearMap.range f = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    refine ⟨fun i => if i = 0 then c else 0, ?_⟩
    simp [f]
  rw [hsurj, finrank_top_eq, Module.finrank_self, finrank_fin2] at hrn
  change Module.finrank K (LinearMap.ker f) = 1
  omega

private lemma line1_inf_line2 (K : Type) [Field K] :
    line1 K ⊓ line2 K = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro v ⟨hv1, hv2⟩
  funext i
  match i with
  | ⟨0, _⟩ => exact hv2
  | ⟨1, _⟩ => exact hv1

private lemma line1_inf_line3 (K : Type) [Field K] :
    line1 K ⊓ line3 K = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro v ⟨hv1, hv3⟩
  have hv1' : v 1 = 0 := hv1
  have hv3' : v 0 - v 1 = 0 := hv3
  have hv0' : v 0 = 0 := by rw [hv1', sub_zero] at hv3'; exact hv3'
  funext i
  match i with
  | ⟨0, _⟩ => exact hv0'
  | ⟨1, _⟩ => exact hv1'

private lemma line2_inf_line3 (K : Type) [Field K] :
    line2 K ⊓ line3 K = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro v ⟨hv2, hv3⟩
  have hv2' : v 0 = 0 := hv2
  have hv3' : v 0 - v 1 = 0 := hv3
  have hv1' : v 1 = 0 := by rw [hv2', zero_sub, neg_eq_zero] at hv3'; exact hv3'
  funext i
  match i with
  | ⟨0, _⟩ => exact hv2'
  | ⟨1, _⟩ => exact hv1'

private lemma filDeg_lineFil {K : Type} [Field K]
    (W L : Submodule K (Fin 2 → K)) :
    filDeg (subFil W (lineFil L)) [-1, 1] =
      2 * (Module.finrank K (W ⊓ L : Submodule K (Fin 2 → K)) : ℚ) - (Module.finrank K W : ℚ) := by
  have hA : subFil W (lineFil L) (-1) = W := by
    have hm1 : (-1 : ℚ) ≤ -1 := le_rfl
    simp only [subFil, lineFil, hm1, ↓reduceIte, inf_top_eq]
  have hB : subFil W (lineFil L) 1 = W ⊓ L := by
    have h1m : ¬ ((1 : ℚ) ≤ -1) := by decide
    have h11 : (1 : ℚ) ≤ 1 := le_rfl
    simp only [subFil, lineFil, h1m, h11, ↓reduceIte]
  simp only [filDeg]
  rw [hA, hB]
  linarith

private lemma not_both_pos_of_inf_bot {K : Type} [Field K]
    (W L₁ L₂ : Submodule K (Fin 2 → K)) (hW1 : Module.finrank K W = 1)
    (hinf : L₁ ⊓ L₂ = ⊥) :
    Module.finrank K (W ⊓ L₁ : Submodule K (Fin 2 → K)) = 0 ∨
      Module.finrank K (W ⊓ L₂ : Submodule K (Fin 2 → K)) = 0 := by
  by_cases h1 : Module.finrank K (W ⊓ L₁ : Submodule K (Fin 2 → K)) = 0
  · exact Or.inl h1
  · right
    by_contra h2
    have hle1 : Module.finrank K (W ⊓ L₁ : Submodule K (Fin 2 → K)) ≤ 1 := by
      rw [← hW1]; exact Submodule.finrank_mono inf_le_left
    have hle2 : Module.finrank K (W ⊓ L₂ : Submodule K (Fin 2 → K)) ≤ 1 := by
      rw [← hW1]; exact Submodule.finrank_mono inf_le_left
    have heq1 : Module.finrank K (W ⊓ L₁ : Submodule K (Fin 2 → K)) = Module.finrank K W := by omega
    have heq2 : Module.finrank K (W ⊓ L₂ : Submodule K (Fin 2 → K)) = Module.finrank K W := by omega
    have hWL1 : W ⊓ L₁ = W := Submodule.eq_of_le_of_finrank_eq inf_le_left heq1
    have hWL2 : W ⊓ L₂ = W := Submodule.eq_of_le_of_finrank_eq inf_le_left heq2
    have hWbot : W = ⊥ := by
      apply le_bot_iff.mp
      rw [← hinf]
      exact le_inf (hWL1 ▸ inf_le_right) (hWL2 ▸ inf_le_right)
    rw [hWbot, finrank_bot] at hW1
    omega

private lemma part4_witnesses (K : Type) [Field K] :
    let Fs2 := [lineFil (line1 K), lineFil (line2 K)]
    let Fs3 := [lineFil (line1 K), lineFil (line2 K), lineFil (line3 K)]
    multiSlope ⊤ Fs2 [-1, 1] = 0 ∧
    IsSemistable Fs2 [-1, 1] ∧
    lineFil (line1 K) 1 ≠ ⊤ ∧ lineFil (line1 K) 1 ≠ ⊥ ∧
    lineFil (line2 K) 1 ≠ ⊤ ∧ lineFil (line2 K) 1 ≠ ⊥ ∧
    multiSlope ⊤ Fs3 [-1, 1] = 0 ∧
    (∀ W : Submodule K (Fin 2 → K), W ≠ ⊥ → W ≠ ⊤ → multiSlope W Fs3 [-1, 1] < 0) := by
  intro Fs2 Fs3
  have h1m : ¬ ((1 : ℚ) ≤ -1) := by decide
  have h11 : (1 : ℚ) ≤ 1 := le_rfl
  have htop2 : multiSlope ⊤ Fs2 [-1, 1] = 0 := by
    simp only [Fs2, multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, filDeg_lineFil]
    rw [top_inf_eq, top_inf_eq, finrank_top_eq, finrank_fin2, finrank_line1, finrank_line2]
    norm_num
  have htop3 : multiSlope ⊤ Fs3 [-1, 1] = 0 := by
    simp only [Fs3, multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, filDeg_lineFil]
    rw [top_inf_eq, top_inf_eq, top_inf_eq, finrank_top_eq, finrank_fin2, finrank_line1,
      finrank_line2, finrank_line3]
    norm_num
  have hdim1_of_proper : ∀ W : Submodule K (Fin 2 → K), W ≠ ⊥ → W ≠ ⊤ → Module.finrank K W = 1 := by
    intro W hbot htop
    have hpos := finrank_pos_of_ne_bot hbot
    have hle : Module.finrank K W ≤ 2 := by
      have h := Submodule.finrank_le W
      rw [finrank_fin2 K] at h
      exact h
    have hne2 : Module.finrank K W ≠ 2 := by
      intro h2
      apply htop
      exact Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top_eq, finrank_fin2]; exact h2)
    omega
  refine ⟨htop2, ?_, ?_, ?_, ?_, ?_, htop3, ?_⟩
  · intro W hW
    rw [htop2]
    by_cases htop : W = ⊤
    · subst htop; rw [htop2]
    · have hW1 := hdim1_of_proper W hW htop
      simp only [Fs2, multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, filDeg_lineFil, hW1, Nat.cast_one, div_one]
      have hd1 : Module.finrank K (W ⊓ line1 K : Submodule K (Fin 2 → K)) ≤ 1 := by
        rw [← hW1]; exact Submodule.finrank_mono inf_le_left
      have hd2 : Module.finrank K (W ⊓ line2 K : Submodule K (Fin 2 → K)) ≤ 1 := by
        rw [← hW1]; exact Submodule.finrank_mono inf_le_left
      rcases not_both_pos_of_inf_bot W (line1 K) (line2 K) hW1 (line1_inf_line2 K) with h0 | h0
      · rw [h0, Nat.cast_zero, mul_zero, zero_sub]
        have hd2q : (Module.finrank K (W ⊓ line2 K : Submodule K (Fin 2 → K)) : ℚ) ≤ 1 :=
          Nat.cast_le.mpr hd2
        linarith
      · rw [h0, Nat.cast_zero, mul_zero, zero_sub]
        have hd1q : (Module.finrank K (W ⊓ line1 K : Submodule K (Fin 2 → K)) : ℚ) ≤ 1 :=
          Nat.cast_le.mpr hd1
        linarith
  · intro h
    simp only [lineFil, h1m, h11, ↓reduceIte] at h
    have hd := congrArg (fun S : Submodule K (Fin 2 → K) => Module.finrank K S) h
    rw [finrank_line1, finrank_top_eq, finrank_fin2] at hd
    omega
  · intro h
    simp only [lineFil, h1m, h11, ↓reduceIte] at h
    have hd := congrArg (fun S : Submodule K (Fin 2 → K) => Module.finrank K S) h
    rw [finrank_line1, finrank_bot] at hd
    omega
  · intro h
    simp only [lineFil, h1m, h11, ↓reduceIte] at h
    have hd := congrArg (fun S : Submodule K (Fin 2 → K) => Module.finrank K S) h
    rw [finrank_line2, finrank_top_eq, finrank_fin2] at hd
    omega
  · intro h
    simp only [lineFil, h1m, h11, ↓reduceIte] at h
    have hd := congrArg (fun S : Submodule K (Fin 2 → K) => Module.finrank K S) h
    rw [finrank_line2, finrank_bot] at hd
    omega
  · intro W hW htop
    have hW1 := hdim1_of_proper W hW htop
    simp only [Fs3, multiSlope, multiDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, filDeg_lineFil, hW1, Nat.cast_one, div_one]
    have hd1 : Module.finrank K (W ⊓ line1 K : Submodule K (Fin 2 → K)) ≤ 1 := by
      rw [← hW1]; exact Submodule.finrank_mono inf_le_left
    have hd2 : Module.finrank K (W ⊓ line2 K : Submodule K (Fin 2 → K)) ≤ 1 := by
      rw [← hW1]; exact Submodule.finrank_mono inf_le_left
    have hd3 : Module.finrank K (W ⊓ line3 K : Submodule K (Fin 2 → K)) ≤ 1 := by
      rw [← hW1]; exact Submodule.finrank_mono inf_le_left
    have h12 := not_both_pos_of_inf_bot W (line1 K) (line2 K) hW1 (line1_inf_line2 K)
    have h13 := not_both_pos_of_inf_bot W (line1 K) (line3 K) hW1 (line1_inf_line3 K)
    have h23 := not_both_pos_of_inf_bot W (line2 K) (line3 K) hW1 (line2_inf_line3 K)
    have hsum : Module.finrank K (W ⊓ line1 K : Submodule K (Fin 2 → K)) +
        Module.finrank K (W ⊓ line2 K : Submodule K (Fin 2 → K)) +
        Module.finrank K (W ⊓ line3 K : Submodule K (Fin 2 → K)) ≤ 1 := by omega
    have hsumq : (Module.finrank K (W ⊓ line1 K : Submodule K (Fin 2 → K)) : ℚ) +
        (Module.finrank K (W ⊓ line2 K : Submodule K (Fin 2 → K)) : ℚ) +
        (Module.finrank K (W ⊓ line3 K : Submodule K (Fin 2 → K)) : ℚ) ≤ 1 := by
      exact_mod_cast hsum
    linarith

end OMA.P_mo_18538

theorem OMA.solution : type_of% @OMA.S_mo_18538.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ _ F qs c hV hqs hF
    exact OMA.P_mo_18538.part1_shift F qs c hV hqs hF
  · intro K V _ _ _ _ F qs hV hqs hF hss
    exact OMA.P_mo_18538.part2_single_collapse F qs hV hqs hF hss
  · intro K V W _ _ _ _ _ _ _ Fs Gs qs T hV hW hqs hFs hGs hmap hssV hssW
    exact OMA.P_mo_18538.part3_abelian Fs Gs qs T hV hW hqs hFs hGs hmap hssV hssW
  · intro K _
    exact OMA.P_mo_18538.part4_witnesses K
