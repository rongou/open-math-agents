import OMAStatements.S_mo_148643

section
open Classical

namespace OMA.P_mo_148643

private noncomputable def Good {n m : ℕ} (clauses : Fin m → Finset (Fin n × Bool))
    (T : Finset (Fin m)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun v => ∀ j ∈ T, ∃ l ∈ clauses j, v l.1 = l.2)

private noncomputable def Bad {n m : ℕ} (clauses : Fin m → Finset (Fin n × Bool))
    (i : Fin m) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun v => ∀ l ∈ clauses i, v l.1 ≠ l.2)

private lemma card_good_insert_add_bad {n m : ℕ} (clauses : Fin m → Finset (Fin n × Bool))
    (T : Finset (Fin m)) (j : Fin m) :
    (Good clauses (insert j T)).card + (Bad clauses j ∩ Good clauses T).card =
      (Good clauses T).card := by
  have hdisj : Disjoint (Good clauses (insert j T)) (Bad clauses j ∩ Good clauses T) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Good, Bad, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert] at hv1 hv2
    obtain ⟨l, hl, hvl⟩ := hv1 j (Or.inl rfl)
    exact hv2.1 l hl hvl
  have hunion : Good clauses (insert j T) ∪ (Bad clauses j ∩ Good clauses T) = Good clauses T := by
    ext v
    simp only [Good, Bad, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert]
    constructor
    · rintro (h | ⟨_, h⟩)
      · intro r hr; exact h r (Or.inr hr)
      · exact h
    · intro h
      by_cases hj : ∃ l ∈ clauses j, v l.1 = l.2
      · left
        rintro r (rfl | hr)
        · exact hj
        · exact h r hr
      · right
        push_neg at hj
        exact ⟨hj, h⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_bad_inter_good_disjoint {n m k : ℕ}
    (clauses : Fin m → Finset (Fin n × Bool)) (i : Fin m) (T : Finset (Fin m))
    (hcard : (clauses i).card = k)
    (hvar : ((clauses i).image Prod.fst).card = k)
    (hdisj : ∀ j ∈ T, Disjoint ((clauses i).image Prod.fst) ((clauses j).image Prod.fst)) :
    (Bad clauses i ∩ Good clauses T).card * 2 ^ k = (Good clauses T).card := by
  set V := (clauses i).image Prod.fst with hV_def
  have hV_card : V.card = k := hvar
  have huniq : ∀ x ∈ V, ∃! b : Bool, (x, b) ∈ clauses i := by
    have hinj : Set.InjOn Prod.fst (clauses i : Set (Fin n × Bool)) := by
      have hle : ((clauses i).image Prod.fst).card = (clauses i).card := by rw [hvar, hcard]
      exact Finset.injOn_of_card_image_eq hle
    intro x hx
    rw [hV_def, Finset.mem_image] at hx
    obtain ⟨⟨x', b⟩, hmem, rfl⟩ := hx
    refine ⟨b, hmem, fun b' hb' => ?_⟩
    have := hinj hb' hmem rfl
    exact Prod.mk.inj this |>.2
  -- Unique falsifying value on V
  let badVal : Fin n → Bool := fun x =>
    if hx : x ∈ V then !(huniq x hx).choose else false
  have hbadVal : ∀ l ∈ clauses i, badVal l.1 ≠ l.2 := by
    intro ⟨x, b⟩ hl
    have hx : x ∈ V := Finset.mem_image.mpr ⟨(x, b), hl, rfl⟩
    simp only [badVal, dif_pos hx]
    have hEq : b = (huniq x hx).choose := (huniq x hx).choose_spec.2 b hl
    rw [hEq]
    cases (huniq x hx).choose <;> decide
  -- Bijection between (Bad clauses i ∩ Good clauses T) × (V → Bool) and Good clauses T
  have hbij : ((Bad clauses i ∩ Good clauses T) ×ˢ (Finset.univ : Finset (V → Bool))).card =
      (Good clauses T).card := by
    refine Finset.card_bij
      (fun p _ => fun x => if hx : x ∈ V then p.2 ⟨x, hx⟩ else p.1 x)
      (fun p hp => ?_) (fun p1 hp1 p2 hp2 heq => ?_) (fun v hv => ?_)
    · simp only [Finset.mem_product, Finset.mem_univ, and_true, Bad, Good, Finset.mem_inter,
        Finset.mem_filter, true_and] at hp ⊢
      intro j hj
      obtain ⟨l, hl, hvl⟩ := hp.2 j hj
      refine ⟨l, hl, ?_⟩
      have hlV : l.1 ∉ V := by
        have h1 : l.1 ∈ (clauses j).image Prod.fst := Finset.mem_image.mpr ⟨l, hl, rfl⟩
        exact Finset.disjoint_right.mp (hdisj j hj) h1
      simp only [dif_neg hlV, hvl]
    · simp only [Finset.mem_product, Finset.mem_univ, and_true, Bad, Good, Finset.mem_inter,
        Finset.mem_filter, true_and] at hp1 hp2
      ext1
      · funext x
        by_cases hx : x ∈ V
        · obtain ⟨b, hb, _⟩ := huniq x hx
          have h1 := hp1.1 (x, b) hb
          have h2 := hp2.1 (x, b) hb
          cases hp1x : p1.1 x <;> cases hp2x : p2.1 x <;> cases b <;> simp_all
        · have hx' := congr_fun heq x
          simp only [dif_neg hx] at hx'
          exact hx'
      · funext ⟨x, hx⟩
        have hx' := congr_fun heq x
        simp only [dif_pos hx] at hx'
        exact hx'
    · refine ⟨(fun x => if x ∈ V then badVal x else v x, fun x => v x.1), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, and_true, Bad, Good, Finset.mem_inter,
          Finset.mem_filter, true_and] at hv ⊢
        refine ⟨?_, ?_⟩
        · intro l hl
          have hlV : l.1 ∈ V := Finset.mem_image.mpr ⟨l, hl, rfl⟩
          simp only [if_pos hlV]
          exact hbadVal l hl
        · intro j hj
          obtain ⟨l, hl, hvl⟩ := hv j hj
          have hlV : l.1 ∉ V := by
            have h1 : l.1 ∈ (clauses j).image Prod.fst := Finset.mem_image.mpr ⟨l, hl, rfl⟩
            exact Finset.disjoint_right.mp (hdisj j hj) h1
          exact ⟨l, hl, by simp only [if_neg hlV, hvl]⟩
      · funext x
        by_cases hx : x ∈ V <;> simp [hx]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, hV_card] at hbij
  exact hbij

private lemma lll_ind {n m k d : ℕ} (clauses : Fin m → Finset (Fin n × Bool))
    (hcard : ∀ i, (clauses i).card = k)
    (hvar : ∀ i, ((clauses i).image Prod.fst).card = k)
    (hdep : ∀ i, ((Finset.univ.erase i).filter
      (fun j => ¬ Disjoint ((clauses i).image Prod.fst) ((clauses j).image Prod.fst))).card ≤ d)
    (hbound : 4 * (d + 1) ≤ 2 ^ k) :
    ∀ s : ℕ, ∀ T : Finset (Fin m), T.card = s →
      0 < (Good clauses T).card ∧
      ∀ i, i ∉ T → 2 * (d + 1) * (Bad clauses i ∩ Good clauses T).card ≤ (Good clauses T).card := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro T hTcard
    have hpos : 0 < (Good clauses T).card := by
      rcases T.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
      · simp [Good]
      · set T' := T.erase j
        have hT'lt : T'.card < s := by
          rw [← hTcard]
          exact Finset.card_erase_lt_of_mem hj
        have hIH := ih T'.card hT'lt T' rfl
        have hbad := hIH.2 j (Finset.notMem_erase j T)
        have hadd := card_good_insert_add_bad clauses T' j
        rw [Finset.insert_erase hj] at hadd
        have hpos' := hIH.1
        have h2 : 2 * (Bad clauses j ∩ Good clauses T').card ≤
            2 * (d + 1) * (Bad clauses j ∩ Good clauses T').card :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    refine ⟨hpos, fun i hi => ?_⟩
    set T1 := T.filter (fun j => ¬ Disjoint ((clauses i).image Prod.fst) ((clauses j).image Prod.fst))
    set T2 := T.filter (fun j => Disjoint ((clauses i).image Prod.fst) ((clauses j).image Prod.fst))
    have hT1_card : T1.card ≤ d := by
      calc T1.card ≤ ((Finset.univ.erase i).filter
            (fun j => ¬ Disjoint ((clauses i).image Prod.fst) ((clauses j).image Prod.fst))).card := by
            apply Finset.card_le_card
            intro j hj
            simp only [T1, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
            exact ⟨fun hji => hi (hji ▸ hj.1), hj.2⟩
        _ ≤ d := hdep i
    have hT_union : T1 ∪ T2 = T := by
      ext j
      simp only [T1, T2, Finset.mem_union, Finset.mem_filter]
      tauto
    have hT_disj : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [T1, T2, Finset.mem_filter] at hj1 hj2
      exact hj1.2 hj2.2
    -- Step A: Bad i ∩ Good T ⊆ Bad i ∩ Good T2
    have hsub : (Bad clauses i ∩ Good clauses T).card ≤ (Bad clauses i ∩ Good clauses T2).card := by
      apply Finset.card_le_card
      intro v hv
      simp only [Bad, Good, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨hv.1, fun j hj => hv.2 j (Finset.mem_of_mem_filter j hj)⟩
    -- Step B: Independence on T2
    have hind : (Bad clauses i ∩ Good clauses T2).card * 2 ^ k = (Good clauses T2).card :=
      card_bad_inter_good_disjoint clauses i T2 (hcard i) (hvar i)
        (fun j hj => (Finset.mem_filter.mp hj).2)
    -- Step C: Peel off T1
    have hpeel : ∀ S : Finset (Fin m), S ⊆ T1 →
        (2 * (d + 1) - 1) ^ S.card * (Good clauses T2).card ≤
        (2 * (d + 1)) ^ S.card * (Good clauses (S ∪ T2)).card := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert j S' hjS' ihS =>
        intro hsubS
        have hS'sub : S' ⊆ T1 := Finset.Subset.trans (Finset.subset_insert j S') hsubS
        have hjT1 : j ∈ T1 := hsubS (Finset.mem_insert_self j S')
        have hjT2 : j ∉ T2 := Finset.disjoint_left.mp hT_disj hjT1
        have hjU : j ∉ S' ∪ T2 := by
          simp [hjS', hjT2]
        have hUsub : S' ∪ T2 ⊆ T.erase j := by
          intro x hx
          rw [Finset.mem_erase]
          refine ⟨fun hxj => hjU (hxj ▸ hx), ?_⟩
          rw [← hT_union, Finset.mem_union]
          rcases Finset.mem_union.mp hx with hxS' | hxT2
          · exact Or.inl (hS'sub hxS')
          · exact Or.inr hxT2
        have hUlt : (S' ∪ T2).card < s := by
          rw [← hTcard]
          calc (S' ∪ T2).card ≤ (T.erase j).card := Finset.card_le_card hUsub
            _ < T.card := Finset.card_erase_lt_of_mem (Finset.mem_of_mem_filter j hjT1)
        have hIHU := (ih (S' ∪ T2).card hUlt (S' ∪ T2) rfl).2 j hjU
        have hadd := card_good_insert_add_bad clauses (S' ∪ T2) j
        have hstep : (2 * (d + 1) - 1) * (Good clauses (S' ∪ T2)).card ≤
            2 * (d + 1) * (Good clauses (insert j (S' ∪ T2))).card := by
          have h1 : 2 * (d + 1) * (Good clauses (S' ∪ T2)).card =
              2 * (d + 1) * (Good clauses (insert j (S' ∪ T2))).card +
              2 * (d + 1) * (Bad clauses j ∩ Good clauses (S' ∪ T2)).card := by
            rw [← mul_add, hadd]
          have h2 : (2 * (d + 1) - 1) * (Good clauses (S' ∪ T2)).card +
              (Good clauses (S' ∪ T2)).card = 2 * (d + 1) * (Good clauses (S' ∪ T2)).card := by
            have := Nat.sub_add_cancel (show 1 ≤ 2 * (d + 1) by omega)
            calc (2 * (d + 1) - 1) * (Good clauses (S' ∪ T2)).card + (Good clauses (S' ∪ T2)).card
                = ((2 * (d + 1) - 1) + 1) * (Good clauses (S' ∪ T2)).card := by ring
              _ = 2 * (d + 1) * (Good clauses (S' ∪ T2)).card := by rw [this]
          omega
        rw [Finset.card_insert_of_notMem hjS', pow_succ, pow_succ, Finset.insert_union]
        calc (2 * (d + 1) - 1) ^ S'.card * (2 * (d + 1) - 1) * (Good clauses T2).card
            = (2 * (d + 1) - 1) * ((2 * (d + 1) - 1) ^ S'.card * (Good clauses T2).card) := by ring
          _ ≤ (2 * (d + 1) - 1) * ((2 * (d + 1)) ^ S'.card * (Good clauses (S' ∪ T2)).card) :=
              Nat.mul_le_mul_left _ (ihS hS'sub)
          _ = (2 * (d + 1)) ^ S'.card * ((2 * (d + 1) - 1) * (Good clauses (S' ∪ T2)).card) := by ring
          _ ≤ (2 * (d + 1)) ^ S'.card * (2 * (d + 1) * (Good clauses (insert j (S' ∪ T2))).card) :=
              Nat.mul_le_mul_left _ hstep
          _ = (2 * (d + 1)) ^ S'.card * (2 * (d + 1)) * (Good clauses (insert j (S' ∪ T2))).card := by ring
    have hpeelT1 := hpeel T1 (Finset.Subset.refl T1)
    rw [hT_union] at hpeelT1
    -- Step D: Bernoulli's inequality: (2*(d+1))^T1.card ≤ 2 * (2*(d+1) - 1)^T1.card
    have hbern : (2 * (d + 1)) ^ T1.card ≤ 2 * (2 * (d + 1) - 1) ^ T1.card := by
      have ha_pos : (0 : ℚ) < (2 * (d + 1) : ℚ) := by positivity
      have hx : (-2 : ℚ) ≤ -(1 / (2 * (d + 1) : ℚ)) := by
        have h1 : (1 : ℚ) ≤ (2 * (d + 1) : ℚ) := by exact_mod_cast (show 1 ≤ 2 * (d + 1) by omega)
        have h2 : (1 / (2 * (d + 1) : ℚ)) ≤ 1 := div_le_one_of_le₀ h1 (le_of_lt ha_pos)
        linarith
      have hpow := one_add_mul_le_pow hx T1.card
      have hhalf : (1 / 2 : ℚ) ≤ 1 + (T1.card : ℚ) * -(1 / (2 * (d + 1) : ℚ)) := by
        have hT1q : (T1.card : ℚ) ≤ (d : ℚ) := by exact_mod_cast hT1_card
        have hdiv : (T1.card : ℚ) / (2 * (d + 1) : ℚ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℚ) < 2)]
          linarith
        linarith [show (T1.card : ℚ) * -(1 / (2 * (d + 1) : ℚ)) = -((T1.card : ℚ) / (2 * (d + 1) : ℚ)) by ring]
      have hq : (1 / 2 : ℚ) ≤ ((2 * (d + 1) - 1 : ℚ) / (2 * (d + 1) : ℚ)) ^ T1.card := by
        have heq : 1 + -(1 / (2 * (d + 1) : ℚ)) = (2 * (d + 1) - 1 : ℚ) / (2 * (d + 1) : ℚ) := by
          field_simp
          ring
        rw [← heq]
        exact le_trans hhalf hpow
      rw [div_pow, le_div_iff₀ (pow_pos ha_pos T1.card)] at hq
      have hq2 : ((2 * (d + 1) : ℚ) ^ T1.card) ≤ 2 * ((2 * (d + 1) - 1 : ℚ) ^ T1.card) := by
        linarith
      have hcast : ((2 * (d + 1) - 1 : ℕ) : ℚ) = (2 * (d + 1) : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * (d + 1))]
        push_cast
        ring
      rw [← hcast] at hq2
      exact_mod_cast hq2
    have hT2_le : (Good clauses T2).card ≤ 2 * (Good clauses T).card := by
      have h1 : (2 * (d + 1)) ^ T1.card * (Good clauses T2).card ≤
          2 * (2 * (d + 1)) ^ T1.card * (Good clauses T).card := by
        calc (2 * (d + 1)) ^ T1.card * (Good clauses T2).card
            ≤ (2 * (2 * (d + 1) - 1) ^ T1.card) * (Good clauses T2).card :=
              Nat.mul_le_mul_right _ hbern
          _ = 2 * ((2 * (d + 1) - 1) ^ T1.card * (Good clauses T2).card) := by ring
          _ ≤ 2 * ((2 * (d + 1)) ^ T1.card * (Good clauses T).card) :=
              Nat.mul_le_mul_left 2 hpeelT1
          _ = 2 * (2 * (d + 1)) ^ T1.card * (Good clauses T).card := by ring
      have hpos_pow : 0 < (2 * (d + 1)) ^ T1.card := pow_pos (by omega) T1.card
      exact Nat.le_of_mul_le_mul_left (by linarith : (2 * (d + 1)) ^ T1.card * (Good clauses T2).card ≤
        (2 * (d + 1)) ^ T1.card * (2 * (Good clauses T).card)) hpos_pow
    -- Step E: Combine
    have hmul : 2 * (d + 1) * (Bad clauses i ∩ Good clauses T).card * 2 ^ k ≤
        (Good clauses T).card * 2 ^ k := by
      calc 2 * (d + 1) * (Bad clauses i ∩ Good clauses T).card * 2 ^ k
          ≤ 2 * (d + 1) * (Bad clauses i ∩ Good clauses T2).card * 2 ^ k := by
            gcongr
        _ = 2 * (d + 1) * ((Bad clauses i ∩ Good clauses T2).card * 2 ^ k) := by ring
        _ = 2 * (d + 1) * (Good clauses T2).card := by rw [hind]
        _ ≤ 2 * (d + 1) * (2 * (Good clauses T).card) := Nat.mul_le_mul_left _ hT2_le
        _ = (Good clauses T).card * (4 * (d + 1)) := by ring
        _ ≤ (Good clauses T).card * 2 ^ k := Nat.mul_le_mul_left _ hbound
    exact Nat.le_of_mul_le_mul_right hmul (by positivity : 0 < 2 ^ k)

end OMA.P_mo_148643

theorem OMA.solution : type_of% @OMA.S_mo_148643.main := by
  intro n m k d clauses hcard hvar hdep hbound
  have hpos := (OMA.P_mo_148643.lll_ind clauses hcard hvar hdep hbound m Finset.univ
    (by simp)).1
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  simp only [OMA.P_mo_148643.Good, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact ⟨v, fun i => hv i trivial⟩

end
