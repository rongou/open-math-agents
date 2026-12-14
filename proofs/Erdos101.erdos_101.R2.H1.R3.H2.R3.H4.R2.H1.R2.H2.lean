import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H1_R2

open Finset
open scoped Classical

private lemma card_filter_pi_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℕ) [NeZero q] (S : Finset α) :
    ((univ : Finset (α → Fin q)).filter (fun ω => ∀ w ∈ S, ω w = 0)).card =
      q ^ (Fintype.card α - S.card) := by
  let e : {ω : α → Fin q // ∀ w ∈ S, ω w = 0} ≃ (↥(univ \ S) → Fin q) :=
    { toFun := fun ⟨ω, _⟩ x => ω x.1
      invFun := fun f => ⟨fun a => if ha : a ∈ S then 0 else f ⟨a, mem_sdiff.mpr ⟨mem_univ a, ha⟩⟩,
        fun w hw => dif_pos hw⟩
      left_inv := fun ⟨ω, hω⟩ => by
        ext a
        by_cases ha : a ∈ S
        · simp [ha, hω a ha]
        · simp [ha]
      right_inv := fun f => by
        ext ⟨a, ha⟩
        have haS : a ∉ S := (mem_sdiff.mp ha).2
        simp [haS] }
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, card_sdiff,
    inter_univ, card_univ]
  simp [Fintype.card_fin]

private lemma sum_pi_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℕ) [NeZero q] (S : Finset α) :
    (∑ ω : α → Fin q, if ∀ w ∈ S, ω w = 0 then (1 : ℝ) else 0) =
      (q : ℝ) ^ (Fintype.card α - S.card) := by
  rw [sum_boole, card_filter_pi_eq_zero]
  norm_cast

private lemma nat_sub_sq_le {a b : ℕ} :
    ((a - b : ℕ) : ℝ) ^ 2 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · have ha : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
    rw [ha, Nat.cast_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

private lemma card_fiber_mem_cert {A : Type} [Fintype A] [DecidableEq A]
    (w : A × A × A) :
    ((univ : Finset (A × A × A)).filter (fun p =>
      (p.1 = w.1 ∧ p.2.1 = w.2.1) ∨ (p.1 = w.1 ∧ p.2.2 = w.2.2) ∨
        (p.2.1 = w.2.1 ∧ p.2.2 = w.2.2))).card ≤ 3 * Fintype.card A := by
  let s1 := (univ : Finset A).image (fun z => (w.1, w.2.1, z))
  let s2 := (univ : Finset A).image (fun y => (w.1, y, w.2.2))
  let s3 := (univ : Finset A).image (fun x => (x, w.2.1, w.2.2))
  have hsub : (univ : Finset (A × A × A)).filter (fun p =>
      (p.1 = w.1 ∧ p.2.1 = w.2.1) ∨ (p.1 = w.1 ∧ p.2.2 = w.2.2) ∨
        (p.2.1 = w.2.1 ∧ p.2.2 = w.2.2)) ⊆ s1 ∪ (s2 ∪ s3) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    simp only [mem_union, mem_image, mem_univ, true_and, s1, s2, s3]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · left; exact ⟨p.2.2, by ext <;> simp [h1, h2]⟩
    · right; left; exact ⟨p.2.1, by ext <;> simp [h1, h3]⟩
    · right; right; exact ⟨p.1, by ext <;> simp [h2, h3]⟩
  calc _ ≤ (s1 ∪ (s2 ∪ s3)).card := card_le_card hsub
    _ ≤ s1.card + (s2 ∪ s3).card := card_union_le _ _
    _ ≤ s1.card + (s2.card + s3.card) := Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ Fintype.card A + (Fintype.card A + Fintype.card A) :=
        Nat.add_le_add card_image_le (Nat.add_le_add card_image_le card_image_le)
    _ = 3 * Fintype.card A := by omega

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H1_R2.H2 := by
  classical
  intro ρ hρ q hq
  haveI : NeZero q := ⟨by omega⟩
  let K : ℕ := Nat.ceil (18 * (q : ℝ) ^ 3 / ρ) + 1
  let N : ℕ := Nat.ceil (Real.sqrt (8 * (q : ℝ) / ρ)) + 1
  refine ⟨K, N, ?_⟩
  intro A _ _ hAN W hWdisj hWcard g hgW seen hseen cnt hcnt
  let m : ℕ := W.card
  have hA_pos : 0 < Fintype.card A := lt_of_lt_of_le (Nat.succ_pos _) hAN
  have hm_ge_8q : (8 * (q : ℝ)) ≤ (m : ℝ) := by
    have h1a : Real.sqrt (8 * (q : ℝ) / ρ) ≤ (Nat.ceil (Real.sqrt (8 * (q : ℝ) / ρ)) : ℝ) :=
      Nat.le_ceil _
    have h1b : (Nat.ceil (Real.sqrt (8 * (q : ℝ) / ρ)) : ℝ) ≤ (N : ℝ) := by
      dsimp [N]; exact_mod_cast Nat.le_succ _
    have h1 : Real.sqrt (8 * (q : ℝ) / ρ) ≤ (N : ℝ) := h1a.trans h1b
    have h2 : (N : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hAN
    have h3 : Real.sqrt (8 * (q : ℝ) / ρ) ≤ (Fintype.card A : ℝ) := h1.trans h2
    have h4 : 8 * (q : ℝ) / ρ ≤ (Fintype.card A : ℝ) ^ 2 := by
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (8 * (q : ℝ) / ρ)]) h3
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h5 : 8 * (q : ℝ) ≤ ρ * (Fintype.card A : ℝ) ^ 2 := by
      linarith [(div_le_iff₀ hρ).mp h4]
    exact h5.trans hWcard
  have hm_ge_8q_nat : 8 * q ≤ m := by exact_mod_cast hm_ge_8q
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- Define U(ω) for ω : W → Fin q
  let U : (W → Fin q) → Finset (A × A × A) :=
    fun ω => (W.attach.filter (fun w => ω w = 0)).image Subtype.val
  have hU_sub : ∀ ω, U ω ⊆ W := by
    intro ω x hx
    rcases mem_image.mp hx with ⟨w, _, rfl⟩
    exact w.2
  have hmem_U : ∀ ω (w : W), w.1 ∈ U ω ↔ ω w = 0 := by
    intro ω w
    constructor
    · intro hw
      rcases mem_image.mp hw with ⟨w', hw', heq⟩
      have : w' = w := Subtype.ext heq
      subst this
      exact (mem_filter.mp hw').2
    · intro hw
      exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_attach _ w, hw⟩, rfl⟩
  have hU_card : ∀ ω, (U ω).card = ∑ w : W, if ω w = 0 then 1 else 0 := by
    intro ω
    rw [card_image_of_injective _ Subtype.val_injective, card_filter, Finset.attach_eq_univ]
  -- Certificate function for p with seen W p
  let cert : A × A × A → Finset W := fun p =>
    if hp : (∃ z, (p.1, p.2.1, z) ∈ W) ∧ (∃ y, (p.1, y, p.2.2) ∈ W) ∧ (∃ x, (x, p.2.1, p.2.2) ∈ W)
    then {⟨(p.1, p.2.1, Classical.choose hp.1), Classical.choose_spec hp.1⟩,
          ⟨(p.1, Classical.choose hp.2.1, p.2.2), Classical.choose_spec hp.2.1⟩,
          ⟨(Classical.choose hp.2.2, p.2.1, p.2.2), Classical.choose_spec hp.2.2⟩}
    else ∅
  have hcert_card : ∀ p, seen W p → p ∉ W → (cert p).card = 3 := by
    intro p hp hpW
    have hsp := (hseen W p).mp hp
    dsimp [cert]
    rw [dif_pos hsp]
    have hne12 : (⟨(p.1, p.2.1, Classical.choose hsp.1), Classical.choose_spec hsp.1⟩ : W) ≠
        ⟨(p.1, Classical.choose hsp.2.1, p.2.2), Classical.choose_spec hsp.2.1⟩ := by
      intro heq
      have h1 : (p.1, p.2.1, Classical.choose hsp.1) = (p.1, Classical.choose hsp.2.1, p.2.2) :=
        congrArg Subtype.val heq
      have hy : p.2.1 = Classical.choose hsp.2.1 := congrArg (fun t => t.2.1) h1
      have hz : Classical.choose hsp.1 = p.2.2 := congrArg (fun t => t.2.2) h1
      have hp_eq : p = (p.1, p.2.1, Classical.choose hsp.1) := by ext <;> simp [hz]
      exact hpW (hp_eq ▸ Classical.choose_spec hsp.1)
    have hne13 : (⟨(p.1, p.2.1, Classical.choose hsp.1), Classical.choose_spec hsp.1⟩ : W) ≠
        ⟨(Classical.choose hsp.2.2, p.2.1, p.2.2), Classical.choose_spec hsp.2.2⟩ := by
      intro heq
      have h1 : (p.1, p.2.1, Classical.choose hsp.1) = (Classical.choose hsp.2.2, p.2.1, p.2.2) :=
        congrArg Subtype.val heq
      have hz : Classical.choose hsp.1 = p.2.2 := congrArg (fun t => t.2.2) h1
      have hp_eq : p = (p.1, p.2.1, Classical.choose hsp.1) := by ext <;> simp [hz]
      exact hpW (hp_eq ▸ Classical.choose_spec hsp.1)
    have hne23 : (⟨(p.1, Classical.choose hsp.2.1, p.2.2), Classical.choose_spec hsp.2.1⟩ : W) ≠
        ⟨(Classical.choose hsp.2.2, p.2.1, p.2.2), Classical.choose_spec hsp.2.2⟩ := by
      intro heq
      have h1 : (p.1, Classical.choose hsp.2.1, p.2.2) = (Classical.choose hsp.2.2, p.2.1, p.2.2) :=
        congrArg Subtype.val heq
      have hy : Classical.choose hsp.2.1 = p.2.1 := congrArg (fun t => t.2.1) h1
      have hp_eq : p = (p.1, Classical.choose hsp.2.1, p.2.2) := by ext <;> simp [hy]
      exact hpW (hp_eq ▸ Classical.choose_spec hsp.2.1)
    rw [card_insert_of_notMem (by simp [hne12, hne13]), card_insert_of_notMem (by simp [hne23]),
      card_singleton]
  have hseen_U : ∀ ω p, seen W p → (seen (U ω) p ↔ ∀ w ∈ cert p, ω w = 0) := by
    intro ω p hp
    have hsp := (hseen W p).mp hp
    rw [hseen (U ω) p]
    dsimp [cert]
    rw [dif_pos hsp]
    constructor
    · rintro ⟨⟨z, hz⟩, ⟨y, hy⟩, ⟨x, hx⟩⟩ w hw
      have hzW : (p.1, p.2.1, z) ∈ W := hU_sub ω hz
      have hyW : (p.1, y, p.2.2) ∈ W := hU_sub ω hy
      have hxW : (x, p.2.1, p.2.2) ∈ W := hU_sub ω hx
      have hzeq : z = Classical.choose hsp.1 := hWdisj.inj₂ hzW (Classical.choose_spec hsp.1)
      have hyeq : y = Classical.choose hsp.2.1 := hWdisj.inj₁ hyW (Classical.choose_spec hsp.2.1)
      have hxeq : x = Classical.choose hsp.2.2 := hWdisj.inj₀ hxW (Classical.choose_spec hsp.2.2)
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (hmem_U ω _).mp (hzeq ▸ hz)
      · exact (hmem_U ω _).mp (hyeq ▸ hy)
      · exact (hmem_U ω _).mp (hxeq ▸ hx)
    · intro hω
      refine ⟨⟨Classical.choose hsp.1, (hmem_U ω ⟨(p.1, p.2.1, Classical.choose hsp.1), Classical.choose_spec hsp.1⟩).mpr (hω _ (by simp))⟩,
              ⟨Classical.choose hsp.2.1, (hmem_U ω ⟨(p.1, Classical.choose hsp.2.1, p.2.2), Classical.choose_spec hsp.2.1⟩).mpr (hω _ (by simp))⟩,
              ⟨Classical.choose hsp.2.2, (hmem_U ω ⟨(Classical.choose hsp.2.2, p.2.1, p.2.2), Classical.choose_spec hsp.2.2⟩).mpr (hω _ (by simp))⟩⟩
  -- Chebyshev bound on bad1
  let bad1 : Finset (W → Fin q) := univ.filter (fun ω => ¬ m ≤ 2 * q * (U ω).card)
  have hcheb_sum : (∑ ω : W → Fin q, ((q : ℝ) * (U ω).card - (m : ℝ)) ^ 2) ≤
      (m : ℝ) * (q : ℝ) * (q : ℝ) ^ m := by
    have hsum1 : (∑ ω : W → Fin q, ((U ω).card : ℝ)) = (m : ℝ) * (q : ℝ) ^ (m - 1) := by
      simp_rw [hU_card, Nat.cast_sum]
      rw [sum_comm]
      calc ∑ w : W, ∑ ω : W → Fin q, ((if ω w = 0 then 1 else 0 : ℕ) : ℝ)
        _ = ∑ w : W, ∑ ω : W → Fin q, (if ∀ x ∈ ({w} : Finset W), ω x = 0 then (1 : ℝ) else 0) := by
            congr 1; ext w; congr 1; ext ω; by_cases h : ω w = 0 <;> simp [h]
        _ = ∑ _w : W, (q : ℝ) ^ (Fintype.card W - 1) := by
            congr 1; ext w; rw [sum_pi_eq_zero]; simp
        _ = (m : ℝ) * (q : ℝ) ^ (m - 1) := by
            rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    have hsum2 : (q : ℝ) ^ 2 * (∑ ω : W → Fin q, ((U ω).card : ℝ) ^ 2) ≤
        (m : ℝ) * (q : ℝ) * (q : ℝ) ^ m + (m : ℝ) ^ 2 * (q : ℝ) ^ m := by
      have hexp : ∀ ω : W → Fin q, ((U ω).card : ℝ) ^ 2 =
          ∑ w₁ : W, ∑ w₂ : W, if ∀ x ∈ ({w₁, w₂} : Finset W), ω x = 0 then (1 : ℝ) else 0 := by
        intro ω
        rw [hU_card, Nat.cast_sum, sq, sum_mul_sum]
        congr 1; ext w₁; congr 1; ext w₂
        split_ifs <;> simp_all
      simp_rw [hexp, mul_sum]
      rw [sum_comm]
      calc ∑ w₁ : W, ∑ ω : W → Fin q, ∑ w₂ : W, (q : ℝ) ^ 2 *
            (if ∀ x ∈ ({w₁, w₂} : Finset W), ω x = 0 then (1 : ℝ) else 0)
        _ = ∑ w₁ : W, ∑ w₂ : W, (q : ℝ) ^ 2 *
            (∑ ω : W → Fin q, if ∀ x ∈ ({w₁, w₂} : Finset W), ω x = 0 then (1 : ℝ) else 0) := by
            congr 1; ext w₁; rw [sum_comm]; congr 1; ext w₂; rw [← mul_sum]
        _ = ∑ w₁ : W, ∑ w₂ : W, (q : ℝ) ^ 2 * (q : ℝ) ^ (m - ({w₁, w₂} : Finset W).card) := by
            congr 1; ext w₁; congr 1; ext w₂; rw [sum_pi_eq_zero, Fintype.card_coe]
        _ ≤ ∑ w₁ : W, ((q : ℝ) * (q : ℝ) ^ m + (m : ℝ) * (q : ℝ) ^ m) := by
            apply sum_le_sum; intro w₁ _
            rw [← sum_erase_add _ _ (mem_univ w₁)]
            have hdiag : (q : ℝ) ^ 2 * (q : ℝ) ^ (m - ({w₁, w₁} : Finset W).card) =
                (q : ℝ) * (q : ℝ) ^ m := by
              have hc : ({w₁, w₁} : Finset W).card = 1 := by simp
              rw [hc, ← pow_add]
              have hex : 2 + (m - 1) = 1 + m := by omega
              rw [hex, pow_add, pow_one]
            have hoff : ∑ w₂ ∈ univ.erase w₁, (q : ℝ) ^ 2 *
                (q : ℝ) ^ (m - ({w₁, w₂} : Finset W).card) ≤ (m : ℝ) * (q : ℝ) ^ m := by
              have hle : ∑ w₂ ∈ univ.erase w₁, (q : ℝ) ^ 2 *
                  (q : ℝ) ^ (m - ({w₁, w₂} : Finset W).card) =
                  ∑ _w₂ ∈ univ.erase w₁, (q : ℝ) ^ m := by
                apply sum_congr rfl; intro w₂ hw₂
                have hne : w₁ ≠ w₂ := (mem_erase.mp hw₂).1.symm
                have hc : ({w₁, w₂} : Finset W).card = 2 := card_pair hne
                rw [hc, ← pow_add, Nat.add_sub_cancel' (by omega : 2 ≤ m)]
              rw [hle, sum_const, nsmul_eq_mul]
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast (card_le_univ (univ.erase w₁)).trans_eq (Fintype.card_coe W)
            linarith
        _ = (m : ℝ) * (q : ℝ) * (q : ℝ) ^ m + (m : ℝ) ^ 2 * (q : ℝ) ^ m := by
            rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
            ring
    have hexp_var : (∑ ω : W → Fin q, ((q : ℝ) * (U ω).card - (m : ℝ)) ^ 2) =
        (q : ℝ) ^ 2 * (∑ ω : W → Fin q, ((U ω).card : ℝ) ^ 2) -
        2 * (q : ℝ) * (m : ℝ) * (∑ ω : W → Fin q, ((U ω).card : ℝ)) +
        (m : ℝ) ^ 2 * (q : ℝ) ^ m := by
      have hsq : ∀ ω : W → Fin q, ((q : ℝ) * (U ω).card - (m : ℝ)) ^ 2 =
          (q : ℝ) ^ 2 * ((U ω).card : ℝ) ^ 2 - 2 * (q : ℝ) * (m : ℝ) * ((U ω).card : ℝ) +
          (m : ℝ) ^ 2 := fun ω => by ring
      simp_rw [hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      ring
    have hq_mul : 2 * (q : ℝ) * (m : ℝ) * ((m : ℝ) * (q : ℝ) ^ (m - 1)) =
        2 * (m : ℝ) ^ 2 * (q : ℝ) ^ m := by
      have : (q : ℝ) * (q : ℝ) ^ (m - 1) = (q : ℝ) ^ m := by
        calc (q : ℝ) * (q : ℝ) ^ (m - 1)
          _ = (q : ℝ) ^ (1 + (m - 1)) := by rw [pow_add, pow_one]
          _ = (q : ℝ) ^ m := by congr 1; omega
      calc 2 * (q : ℝ) * (m : ℝ) * ((m : ℝ) * (q : ℝ) ^ (m - 1))
        _ = 2 * (m : ℝ) ^ 2 * ((q : ℝ) * (q : ℝ) ^ (m - 1)) := by ring
        _ = 2 * (m : ℝ) ^ 2 * (q : ℝ) ^ m := by rw [this]
    rw [hexp_var, hsum1, hq_mul]
    linarith
  have hbad1_bound : (bad1.card : ℝ) * (m : ℝ) ^ 2 ≤
      4 * (m : ℝ) * (q : ℝ) * (q : ℝ) ^ m := by
    have hpt : ∀ ω ∈ bad1, (m : ℝ) ^ 2 ≤ 4 * ((q : ℝ) * (U ω).card - (m : ℝ)) ^ 2 := by
      intro ω hω
      have hlt : 2 * q * (U ω).card < m := Nat.lt_of_not_ge (mem_filter.mp hω).2
      have hltr : 2 * (q : ℝ) * ((U ω).card : ℝ) < (m : ℝ) := by exact_mod_cast hlt
      have hdiff : (m : ℝ) / 2 < (m : ℝ) - (q : ℝ) * ((U ω).card : ℝ) := by linarith
      have hsq : ((m : ℝ) / 2) ^ 2 ≤ ((q : ℝ) * ((U ω).card : ℝ) - (m : ℝ)) ^ 2 := by
        nlinarith
      linarith
    calc (bad1.card : ℝ) * (m : ℝ) ^ 2
      _ = ∑ _ω ∈ bad1, (m : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ bad1, 4 * ((q : ℝ) * (U ω).card - (m : ℝ)) ^ 2 := sum_le_sum hpt
      _ ≤ ∑ ω : W → Fin q, 4 * ((q : ℝ) * (U ω).card - (m : ℝ)) ^ 2 :=
          sum_le_univ_sum_of_nonneg (fun _ => by positivity)
      _ = 4 * ∑ ω : W → Fin q, ((q : ℝ) * (U ω).card - (m : ℝ)) ^ 2 := by rw [← mul_sum]
      _ ≤ 4 * ((m : ℝ) * (q : ℝ) * (q : ℝ) ^ m) := mul_le_mul_of_nonneg_left hcheb_sum (by norm_num)
      _ = 4 * (m : ℝ) * (q : ℝ) * (q : ℝ) ^ m := by ring
  have hbad1_half : (bad1.card : ℝ) ≤ (1 / 2 : ℝ) * (q : ℝ) ^ m := by
    have h1 : 4 * (m : ℝ) * (q : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 2 := by nlinarith
    have h2 : (bad1.card : ℝ) * (m : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (q : ℝ) ^ m * (m : ℝ) ^ 2 := by
      calc (bad1.card : ℝ) * (m : ℝ) ^ 2
        _ ≤ 4 * (m : ℝ) * (q : ℝ) * (q : ℝ) ^ m := hbad1_bound
        _ ≤ (1 / 2 : ℝ) * (m : ℝ) ^ 2 * (q : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 2 : ℝ) * (q : ℝ) ^ m * (m : ℝ) ^ 2 := by ring
    exact le_of_mul_le_mul_right h2 (sq_pos_of_pos hm_real_pos)
  -- Second moment bound on X(ω)
  let D : Finset ℝˣ := (univ.image g).erase 1
  let X : (W → Fin q) → ℝ :=
    fun ω => ∑ v ∈ D, ((q ^ 3 * cnt (U ω) v - cnt W v : ℕ) : ℝ) ^ 2
  have hX_sum : (∑ ω : W → Fin q, X ω) ≤
      (9 * (q : ℝ) ^ 3 / ρ) * (m : ℝ) ^ 2 * (q : ℝ) ^ m := by
    have hX_le : ∀ ω, X ω ≤
        ∑ v ∈ D, ((q : ℝ) ^ 3 * (cnt (U ω) v : ℝ) - (cnt W v : ℝ)) ^ 2 := by
      intro ω
      apply sum_le_sum; intro v _
      exact_mod_cast (nat_sub_sq_le (a := q ^ 3 * cnt (U ω) v) (b := cnt W v))
    have hsum_le : (∑ ω : W → Fin q, X ω) ≤
        ∑ v ∈ D, ∑ ω : W → Fin q, ((q : ℝ) ^ 3 * (cnt (U ω) v : ℝ) - (cnt W v : ℝ)) ^ 2 := by
      calc ∑ ω : W → Fin q, X ω
        _ ≤ ∑ ω : W → Fin q, ∑ v ∈ D, ((q : ℝ) ^ 3 * (cnt (U ω) v : ℝ) - (cnt W v : ℝ)) ^ 2 :=
            sum_le_sum (fun ω _ => hX_le ω)
        _ = ∑ v ∈ D, ∑ ω : W → Fin q, ((q : ℝ) ^ 3 * (cnt (U ω) v : ℝ) - (cnt W v : ℝ)) ^ 2 :=
            sum_comm
    have hv_bound : ∀ v ∈ D,
        (∑ ω : W → Fin q, ((q : ℝ) ^ 3 * (cnt (U ω) v : ℝ) - (cnt W v : ℝ)) ^ 2) ≤
        (q : ℝ) ^ 3 * (q : ℝ) ^ m *
          ((((univ.filter fun p => seen W p ∧ g p = v) ×ˢ
              (univ.filter fun p => seen W p ∧ g p = v)).filter
              (fun pp => ¬ Disjoint (cert pp.1) (cert pp.2))).card : ℝ) := by
      intro v hv
      have hv1 : v ≠ 1 := (mem_erase.mp hv).1
      let Sv := univ.filter (fun p : A × A × A => seen W p ∧ g p = v)
      have hSv_card : Sv.card = cnt W v := (hcnt W v).symm
      have hSv_U : ∀ ω, (cnt (U ω) v : ℝ) =
          ∑ p ∈ Sv, if ∀ w ∈ cert p, ω w = 0 then (1 : ℝ) else 0 := by
        intro ω
        rw [hcnt (U ω) v]
        have hflt : univ.filter (fun p => seen (U ω) p ∧ g p = v) =
            Sv.filter (fun p => ∀ w ∈ cert p, ω w = 0) := by
          ext p
          simp only [mem_filter, mem_univ, true_and, Sv]
          constructor
          · rintro ⟨hpU, hgp⟩
            have hpW : seen W p := by
              rw [hseen W p]
              have h1 := (hseen (U ω) p).mp hpU
              exact ⟨⟨h1.1.choose, hU_sub ω h1.1.choose_spec⟩,
                     ⟨h1.2.1.choose, hU_sub ω h1.2.1.choose_spec⟩,
                     ⟨h1.2.2.choose, hU_sub ω h1.2.2.choose_spec⟩⟩
            exact ⟨⟨hpW, hgp⟩, (hseen_U ω p hpW).mp hpU⟩
          · rintro ⟨⟨hpW, hgp⟩, hcert⟩
            exact ⟨(hseen_U ω p hpW).mpr hcert, hgp⟩
        rw [hflt, card_filter, Nat.cast_sum]
        congr 1; ext p; split_ifs <;> simp
      have hcert_Sv : ∀ p ∈ Sv, (cert p).card = 3 := by
        intro p hp
        have hp' := (mem_filter.mp hp).2
        have hpW : p ∉ W := fun h => hv1 (hp'.2 ▸ hgW p h)
        exact hcert_card p hp'.1 hpW
      have hmean : (∑ ω : W → Fin q, (cnt (U ω) v : ℝ)) =
          (cnt W v : ℝ) * (q : ℝ) ^ (m - 3) := by
        simp_rw [hSv_U]
        rw [sum_comm]
        calc ∑ p ∈ Sv, ∑ ω : W → Fin q, (if ∀ w ∈ cert p, ω w = 0 then (1 : ℝ) else 0)
          _ = ∑ p ∈ Sv, (q : ℝ) ^ (m - (cert p).card) := by
              congr 1; ext p; rw [sum_pi_eq_zero, Fintype.card_coe]
          _ = ∑ _p ∈ Sv, (q : ℝ) ^ (m - 3) := by
              apply sum_congr rfl; intro p hp; rw [hcert_Sv p hp]
          _ = (cnt W v : ℝ) * (q : ℝ) ^ (m - 3) := by
              rw [sum_const, hSv_card, nsmul_eq_mul]
      have hsec : (q : ℝ) ^ 6 * (∑ ω : W → Fin q, (cnt (U ω) v : ℝ) ^ 2) ≤
          (cnt W v : ℝ) ^ 2 * (q : ℝ) ^ m +
          (q : ℝ) ^ 3 * (q : ℝ) ^ m *
            (((Sv ×ˢ Sv).filter (fun pp => ¬ Disjoint (cert pp.1) (cert pp.2))).card : ℝ) := by
        have hexp : ∀ ω, (cnt (U ω) v : ℝ) ^ 2 =
            ∑ p ∈ Sv, ∑ p' ∈ Sv,
              if ∀ w ∈ cert p ∪ cert p', ω w = 0 then (1 : ℝ) else 0 := by
          intro ω
          rw [hSv_U, sq, sum_mul_sum]
          congr 1; ext p; congr 1; ext p'
          have hiff : (∀ w ∈ cert p, ω w = 0) ∧ (∀ w ∈ cert p', ω w = 0) ↔
              ∀ w ∈ cert p ∪ cert p', ω w = 0 := by
            simp only [mem_union, or_imp, forall_and]
          by_cases h1 : ∀ w ∈ cert p, ω w = 0 <;> by_cases h2 : ∀ w ∈ cert p', ω w = 0
          · have h12 : ∀ w ∈ cert p ∪ cert p', ω w = 0 := hiff.mp ⟨h1, h2⟩
            rw [if_pos h1, if_pos h2, if_pos h12, mul_one]
          · have h12 : ¬ ∀ w ∈ cert p ∪ cert p', ω w = 0 := fun h => h2 (hiff.mpr h).2
            rw [if_pos h1, if_neg h2, if_neg h12, mul_zero]
          · have h12 : ¬ ∀ w ∈ cert p ∪ cert p', ω w = 0 := fun h => h1 (hiff.mpr h).1
            rw [if_neg h1, if_pos h2, if_neg h12, zero_mul]
          · have h12 : ¬ ∀ w ∈ cert p ∪ cert p', ω w = 0 := fun h => h1 (hiff.mpr h).1
            rw [if_neg h1, if_neg h2, if_neg h12, zero_mul]
        simp_rw [hexp, mul_sum]
        rw [sum_comm]
        have hswap : (∑ p ∈ Sv, ∑ ω : W → Fin q, ∑ p' ∈ Sv,
            (q : ℝ) ^ 6 * (if ∀ w ∈ cert p ∪ cert p', ω w = 0 then (1 : ℝ) else 0)) =
            ∑ pp ∈ Sv ×ˢ Sv, (q : ℝ) ^ 6 *
              (∑ ω : W → Fin q, if ∀ w ∈ cert pp.1 ∪ cert pp.2, ω w = 0 then (1 : ℝ) else 0) := by
          rw [sum_product]
          congr 1; ext p; rw [sum_comm]; congr 1; ext p'; rw [← mul_sum]
        rw [hswap]
        rw [← sum_filter_add_sum_filter_not (Sv ×ˢ Sv) (fun pp => Disjoint (cert pp.1) (cert pp.2))]
        have hdisj : ∑ pp ∈ (Sv ×ˢ Sv).filter (fun pp => Disjoint (cert pp.1) (cert pp.2)),
            (q : ℝ) ^ 6 *
              (∑ ω : W → Fin q, if ∀ w ∈ cert pp.1 ∪ cert pp.2, ω w = 0 then (1 : ℝ) else 0) ≤
            (cnt W v : ℝ) ^ 2 * (q : ℝ) ^ m := by
          have heq : ∑ pp ∈ (Sv ×ˢ Sv).filter (fun pp => Disjoint (cert pp.1) (cert pp.2)),
              (q : ℝ) ^ 6 *
                (∑ ω : W → Fin q, if ∀ w ∈ cert pp.1 ∪ cert pp.2, ω w = 0 then (1 : ℝ) else 0) =
              ∑ _pp ∈ (Sv ×ˢ Sv).filter (fun pp => Disjoint (cert pp.1) (cert pp.2)),
                (q : ℝ) ^ m := by
            apply sum_congr rfl; intro pp hpp
            have hpp' := mem_filter.mp hpp
            have hmem := mem_product.mp hpp'.1
            rw [sum_pi_eq_zero, Fintype.card_coe, card_union_of_disjoint hpp'.2,
              hcert_Sv pp.1 hmem.1, hcert_Sv pp.2 hmem.2, ← pow_add]
            have hm6 : 6 + (m - (3 + 3)) = m := by omega
            rw [hm6]
          rw [heq, sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hle : ((Sv ×ˢ Sv).filter (fun pp => Disjoint (cert pp.1) (cert pp.2))).card ≤
              (Sv ×ˢ Sv).card := card_filter_le _ _
          rw [card_product, ← sq, hSv_card] at hle
          exact_mod_cast hle
        have hndisj : ∑ pp ∈ (Sv ×ˢ Sv).filter (fun pp => ¬ Disjoint (cert pp.1) (cert pp.2)),
            (q : ℝ) ^ 6 *
              (∑ ω : W → Fin q, if ∀ w ∈ cert pp.1 ∪ cert pp.2, ω w = 0 then (1 : ℝ) else 0) ≤
            (q : ℝ) ^ 3 * (q : ℝ) ^ m *
              (((Sv ×ˢ Sv).filter (fun pp => ¬ Disjoint (cert pp.1) (cert pp.2))).card : ℝ) := by
          have hpt : ∀ pp ∈ (Sv ×ˢ Sv).filter (fun pp => ¬ Disjoint (cert pp.1) (cert pp.2)),
              (q : ℝ) ^ 6 *
                (∑ ω : W → Fin q, if ∀ w ∈ cert pp.1 ∪ cert pp.2, ω w = 0 then (1 : ℝ) else 0) ≤
                (q : ℝ) ^ 3 * (q : ℝ) ^ m := by
            intro pp hpp
            have hmem := mem_product.mp (mem_filter.mp hpp).1
            have hle : (∑ ω : W → Fin q, if ∀ w ∈ cert pp.1 ∪ cert pp.2, ω w = 0 then (1 : ℝ) else 0) ≤
                (∑ ω : W → Fin q, if ∀ w ∈ cert pp.1, ω w = 0 then (1 : ℝ) else 0) := by
              apply sum_le_sum; intro ω _
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso; exact h2 (fun w hw => h1 w (mem_union_left _ hw))
              · exact zero_le_one
              · exact le_rfl
            calc (q : ℝ) ^ 6 * (∑ ω : W → Fin q, if ∀ w ∈ cert pp.1 ∪ cert pp.2, ω w = 0 then (1 : ℝ) else 0)
              _ ≤ (q : ℝ) ^ 6 * (∑ ω : W → Fin q, if ∀ w ∈ cert pp.1, ω w = 0 then (1 : ℝ) else 0) :=
                  mul_le_mul_of_nonneg_left hle (by positivity)
              _ = (q : ℝ) ^ 6 * (q : ℝ) ^ (m - 3) := by
                  rw [sum_pi_eq_zero, Fintype.card_coe, hcert_Sv pp.1 hmem.1]
              _ = (q : ℝ) ^ 3 * ((q : ℝ) ^ 3 * (q : ℝ) ^ (m - 3)) := by ring
              _ = (q : ℝ) ^ 3 * (q : ℝ) ^ m := by
                  rw [← pow_add, Nat.add_sub_cancel' (by omega : 3 ≤ m)]
          calc _ ≤ ∑ _pp ∈ (Sv ×ˢ Sv).filter (fun pp => ¬ Disjoint (cert pp.1) (cert pp.2)),
                (q : ℝ) ^ 3 * (q : ℝ) ^ m := sum_le_sum hpt
            _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
        exact add_le_add hdisj hndisj
      have hexp_sq : (∑ ω : W → Fin q, ((q : ℝ) ^ 3 * (cnt (U ω) v : ℝ) - (cnt W v : ℝ)) ^ 2) =
          (q : ℝ) ^ 6 * (∑ ω : W → Fin q, (cnt (U ω) v : ℝ) ^ 2) -
          2 * (q : ℝ) ^ 3 * (cnt W v : ℝ) * (∑ ω : W → Fin q, (cnt (U ω) v : ℝ)) +
          (cnt W v : ℝ) ^ 2 * (q : ℝ) ^ m := by
        have hsq : ∀ ω, ((q : ℝ) ^ 3 * (cnt (U ω) v : ℝ) - (cnt W v : ℝ)) ^ 2 =
            (q : ℝ) ^ 6 * (cnt (U ω) v : ℝ) ^ 2 -
            2 * (q : ℝ) ^ 3 * (cnt W v : ℝ) * (cnt (U ω) v : ℝ) + (cnt W v : ℝ) ^ 2 :=
          fun ω => by ring
        simp_rw [hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
          Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        ring
      have hq3_mul : 2 * (q : ℝ) ^ 3 * (cnt W v : ℝ) * ((cnt W v : ℝ) * (q : ℝ) ^ (m - 3)) =
          2 * (cnt W v : ℝ) ^ 2 * (q : ℝ) ^ m := by
        have : (q : ℝ) ^ 3 * (q : ℝ) ^ (m - 3) = (q : ℝ) ^ m := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : 3 ≤ m)]
        calc 2 * (q : ℝ) ^ 3 * (cnt W v : ℝ) * ((cnt W v : ℝ) * (q : ℝ) ^ (m - 3))
          _ = 2 * (cnt W v : ℝ) ^ 2 * ((q : ℝ) ^ 3 * (q : ℝ) ^ (m - 3)) := by ring
          _ = 2 * (cnt W v : ℝ) ^ 2 * (q : ℝ) ^ m := by rw [this]
      rw [hexp_sq, hmean, hq3_mul]
      linarith
    -- Now bound the sum over v ∈ D of non-disjoint pairs
    let AllPairs : Finset ((A × A × A) × (A × A × A)) :=
      (univ ×ˢ univ).filter (fun pp => seen W pp.1 ∧ seen W pp.2 ∧ ¬ Disjoint (cert pp.1) (cert pp.2))
    have hsum_pairs : (∑ v ∈ D,
        (((univ.filter fun p => seen W p ∧ g p = v) ×ˢ
          (univ.filter fun p => seen W p ∧ g p = v)).filter
          (fun pp => ¬ Disjoint (cert pp.1) (cert pp.2))).card) ≤ AllPairs.card := by
      rw [← card_biUnion]
      · apply card_le_card
        intro pp hpp
        rcases mem_biUnion.mp hpp with ⟨v, _, hpp'⟩
        have h1 := mem_filter.mp hpp'
        have h2 := mem_product.mp h1.1
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
          (mem_filter.mp h2.1).2.1, (mem_filter.mp h2.2).2.1, h1.2⟩
      · intro v₁ _ v₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro pp h1 h2
        have hp1 := (mem_filter.mp (mem_product.mp (mem_filter.mp h1).1).1).2.2
        have hp2 := (mem_filter.mp (mem_product.mp (mem_filter.mp h2).1).1).2.2
        exact hne (hp1.symm.trans hp2)
    have hAllPairs_le : AllPairs.card ≤ m * (9 * (Fintype.card A) ^ 2) := by
      have hsub : AllPairs ⊆ univ.biUnion (fun w : W =>
          (univ.filter (fun p => seen W p ∧ w ∈ cert p)) ×ˢ
          (univ.filter (fun p => seen W p ∧ w ∈ cert p))) := by
        intro pp hpp
        have h1 := (mem_filter.mp hpp).2
        obtain ⟨w, hw1, hw2⟩ := not_disjoint_iff.mp h1.2.2
        exact mem_biUnion.mpr ⟨w, mem_univ w, mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, h1.1, hw1⟩, mem_filter.mpr ⟨mem_univ _, h1.2.1, hw2⟩⟩⟩
      calc AllPairs.card
        _ ≤ (univ.biUnion (fun w : W =>
            (univ.filter (fun p => seen W p ∧ w ∈ cert p)) ×ˢ
            (univ.filter (fun p => seen W p ∧ w ∈ cert p)))).card := card_le_card hsub
        _ ≤ ∑ w : W, ((univ.filter (fun p => seen W p ∧ w ∈ cert p)) ×ˢ
            (univ.filter (fun p => seen W p ∧ w ∈ cert p))).card := card_biUnion_le
        _ = ∑ w : W, (univ.filter (fun p => seen W p ∧ w ∈ cert p)).card ^ 2 := by
            congr 1; ext w; rw [card_product, sq]
        _ ≤ ∑ _w : W, 9 * (Fintype.card A) ^ 2 := by
            apply sum_le_sum; intro w _
            have hfib : (univ.filter (fun p => seen W p ∧ w ∈ cert p)).card ≤
                3 * Fintype.card A := by
              have hsub' : univ.filter (fun p => seen W p ∧ w ∈ cert p) ⊆
                  univ.filter (fun p => (p.1 = w.1.1 ∧ p.2.1 = w.1.2.1) ∨
                    (p.1 = w.1.1 ∧ p.2.2 = w.1.2.2) ∨ (p.2.1 = w.1.2.1 ∧ p.2.2 = w.1.2.2)) := by
                intro p hp
                have hp' := (mem_filter.mp hp).2
                have hsp := (hseen W p).mp hp'.1
                have hw := hp'.2
                dsimp [cert] at hw
                rw [dif_pos hsp] at hw
                simp only [mem_insert, mem_singleton] at hw
                simp only [mem_filter, mem_univ, true_and]
                rcases hw with rfl | rfl | rfl
                · left; exact ⟨rfl, rfl⟩
                · right; left; exact ⟨rfl, rfl⟩
                · right; right; exact ⟨rfl, rfl⟩
              exact (card_le_card hsub').trans (card_fiber_mem_cert w.1)
            calc (univ.filter (fun p => seen W p ∧ w ∈ cert p)).card ^ 2
              _ ≤ (3 * Fintype.card A) ^ 2 := Nat.pow_le_pow_left hfib 2
              _ = 9 * (Fintype.card A) ^ 2 := by ring
        _ = m * (9 * (Fintype.card A) ^ 2) := by
            rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; rfl
    calc ∑ ω : W → Fin q, X ω
      _ ≤ ∑ v ∈ D, (q : ℝ) ^ 3 * (q : ℝ) ^ m *
            ((((univ.filter fun p => seen W p ∧ g p = v) ×ˢ
              (univ.filter fun p => seen W p ∧ g p = v)).filter
              (fun pp => ¬ Disjoint (cert pp.1) (cert pp.2))).card : ℝ) :=
          hsum_le.trans (sum_le_sum hv_bound)
      _ = (q : ℝ) ^ 3 * (q : ℝ) ^ m *
            ((∑ v ∈ D, (((univ.filter fun p => seen W p ∧ g p = v) ×ˢ
              (univ.filter fun p => seen W p ∧ g p = v)).filter
              (fun pp => ¬ Disjoint (cert pp.1) (cert pp.2))).card : ℕ) : ℝ) := by
          rw [← mul_sum, Nat.cast_sum]
      _ ≤ (q : ℝ) ^ 3 * (q : ℝ) ^ m * (AllPairs.card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hsum_pairs
      _ ≤ (q : ℝ) ^ 3 * (q : ℝ) ^ m * ((m : ℝ) * (9 * (Fintype.card A : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast hAllPairs_le
      _ ≤ (q : ℝ) ^ 3 * (q : ℝ) ^ m * ((m : ℝ) * (9 / ρ * (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hA2 : (Fintype.card A : ℝ) ^ 2 ≤ (m : ℝ) / ρ := (le_div_iff₀' hρ).mpr hWcard
          have hA3 : 9 * (Fintype.card A : ℝ) ^ 2 ≤ 9 / ρ * (m : ℝ) := by
            calc 9 * (Fintype.card A : ℝ) ^ 2 ≤ 9 * ((m : ℝ) / ρ) :=
                  mul_le_mul_of_nonneg_left hA2 (by norm_num)
              _ = 9 / ρ * (m : ℝ) := by ring
          exact hA3
      _ = (9 * (q : ℝ) ^ 3 / ρ) * (m : ℝ) ^ 2 * (q : ℝ) ^ m := by ring
  -- Markov bound on bad2
  let bad2 : Finset (W → Fin q) :=
    univ.filter (fun ω => ¬ ∑ v ∈ D, (q ^ 3 * cnt (U ω) v - cnt W v) ^ 2 ≤ K * m ^ 2)
  have hK_gt : 2 * (9 * (q : ℝ) ^ 3 / ρ) < (K : ℝ) := by
    have h0 : 2 * (9 * (q : ℝ) ^ 3 / ρ) = 18 * (q : ℝ) ^ 3 / ρ := by ring
    have h1 : 18 * (q : ℝ) ^ 3 / ρ ≤ (Nat.ceil (18 * (q : ℝ) ^ 3 / ρ) : ℝ) := Nat.le_ceil _
    have h2 : (K : ℝ) = (Nat.ceil (18 * (q : ℝ) ^ 3 / ρ) : ℝ) + 1 := by
      dsimp [K]; push_cast; rfl
    linarith
  have hbad2_half : (bad2.card : ℝ) < (1 / 2 : ℝ) * (q : ℝ) ^ m := by
    have hmarkov : (bad2.card : ℝ) * ((K : ℝ) * (m : ℝ) ^ 2) ≤ ∑ ω : W → Fin q, X ω := by
      calc (bad2.card : ℝ) * ((K : ℝ) * (m : ℝ) ^ 2)
        _ = ∑ _ω ∈ bad2, (K : ℝ) * (m : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ bad2, X ω := by
            apply sum_le_sum; intro ω hω
            have hlt : K * m ^ 2 < ∑ v ∈ D, (q ^ 3 * cnt (U ω) v - cnt W v) ^ 2 :=
              Nat.lt_of_not_ge (mem_filter.mp hω).2
            have hltr : (K : ℝ) * (m : ℝ) ^ 2 ≤ X ω := by
              dsimp [X]; exact_mod_cast le_of_lt hlt
            exact hltr
        _ ≤ ∑ ω : W → Fin q, X ω :=
            sum_le_univ_sum_of_nonneg (fun ω => sum_nonneg (fun _ _ => sq_nonneg _))
    have hlt : (bad2.card : ℝ) * ((K : ℝ) * (m : ℝ) ^ 2) <
        (1 / 2 : ℝ) * (q : ℝ) ^ m * ((K : ℝ) * (m : ℝ) ^ 2) := by
      calc (bad2.card : ℝ) * ((K : ℝ) * (m : ℝ) ^ 2)
        _ ≤ (9 * (q : ℝ) ^ 3 / ρ) * (m : ℝ) ^ 2 * (q : ℝ) ^ m := hmarkov.trans hX_sum
        _ = (1 / 2 : ℝ) * (q : ℝ) ^ m * ((2 * (9 * (q : ℝ) ^ 3 / ρ)) * (m : ℝ) ^ 2) := by ring
        _ < (1 / 2 : ℝ) * (q : ℝ) ^ m * ((K : ℝ) * (m : ℝ) ^ 2) := by
            apply mul_lt_mul_of_pos_left _ (by positivity)
            exact mul_lt_mul_of_pos_right hK_gt (sq_pos_of_pos hm_real_pos)
    exact lt_of_mul_lt_mul_right hlt (by positivity)
  -- Union bound: ∃ ω ∉ bad1 ∪ bad2
  by_contra! hnone
  have huniv : (univ : Finset (W → Fin q)) ⊆ bad1 ∪ bad2 := by
    intro ω _
    by_cases h1 : m ≤ 2 * q * (U ω).card
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, not_le.mpr (hnone (U ω) (hU_sub ω) h1)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
  have hcard_le : Fintype.card (W → Fin q) ≤ bad1.card + bad2.card :=
    (card_le_card huniv).trans (card_union_le _ _)
  have hcard_eq : (Fintype.card (W → Fin q) : ℝ) = (q : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    push_cast; rfl
  have hcard_ler : (q : ℝ) ^ m ≤ (bad1.card : ℝ) + (bad2.card : ℝ) := by
    rw [← hcard_eq]; exact_mod_cast hcard_le
  linarith
