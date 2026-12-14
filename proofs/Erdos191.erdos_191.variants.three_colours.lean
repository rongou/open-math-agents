import FormalConjectures.ErdosProblems.«191»

/-! Three colors suffice to keep all monochromatic logarithmic weights bounded. -/

open Finset

private lemma small_mono (A : Type*) [Fintype A] (L : ℕ) (hA : Fintype.card A ≤ 2 ^ L) :
    ∃ c : Finset A → Bool, ∀ X : Finset A,
      (∃ b, ∀ e ∈ X.powersetCard 2, c e = b) → X.card < 2 * L + 3 := by
  classical
  let k := 2 * L + 3
  by_cases hk : k ≤ Fintype.card A
  swap
  · exact ⟨fun _ => false, fun X _ => (card_le_univ X).trans_lt (lt_of_not_ge hk)⟩
  let bad (b : Bool) (X : Finset A) := (univ : Finset (Finset A → Bool)).filter
    fun c => ∀ e ∈ X.powersetCard 2, c e = b
  let N := Fintype.card (Finset A)
  let cfg := (univ : Finset Bool) ×ˢ (univ : Finset A).powersetCard k
  let badAll := cfg.biUnion fun i => bad i.1 i.2
  have hbad (b : Bool) (X : Finset A) (hX : X.card = k) : (bad b X).card ≤ 2 ^ (N - k.choose 2) := by
    let W := (X.powersetCard 2)ᶜ
    let f : bad b X ↪ (W → Bool) := ⟨fun c e => c.1 e.1, fun c d h =>
      Subtype.ext <| funext fun e => if he : e ∈ X.powersetCard 2 then
        ((mem_filter.1 c.2).2 e he).trans ((mem_filter.1 d.2).2 e he).symm
      else congrFun h ⟨e, mem_compl.2 he⟩⟩
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, W, card_compl,
      card_powersetCard, hX, N] using Fintype.card_le_of_embedding f
  have hchoose : k.choose 2 = k * (L + 1) := by
    rw [Nat.choose_two_right, show k - 1 = (L + 1) * 2 by dsimp [k]; omega, ← Nat.mul_assoc]; simp
  have hn : k.choose 2 ≤ N := by
    obtain ⟨X, _, hX⟩ := exists_subset_card_eq (show k ≤ (univ : Finset A).card by simpa using hk)
    rw [← hX, ← card_powersetCard]; exact card_le_univ _
  have hix : cfg.card ≤ 2 ^ (L * k + 1) := by
    simp only [cfg, card_product, card_univ, Fintype.card_bool, card_powersetCard]
    calc _ ≤ 2 * (Fintype.card A) ^ k := Nat.mul_le_mul_left 2 (Nat.choose_le_pow _ _)
      _ ≤ 2 * (2 ^ L) ^ k := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hA _)
      _ = _ := by rw [← pow_mul, pow_succ, mul_comm]
  have hsmall : badAll.card < (univ : Finset (Finset A → Bool)).card := by
    calc badAll.card ≤ cfg.card * 2 ^ (N - k.choose 2) :=
          card_biUnion_le_card_mul _ _ _ fun i hi => hbad _ _ (mem_powersetCard.1 (mem_product.1 hi).2).2
      _ ≤ 2 ^ (L * k + 1) * 2 ^ (N - k.choose 2) := Nat.mul_le_mul_right _ hix
      _ = 2 ^ (L * k + 1 + (N - k.choose 2)) := (pow_add _ _ _).symm
      _ < 2 ^ N := Nat.pow_lt_pow_right (by decide) (by
          have : L * k + 1 < k.choose 2 := by rw [hchoose]; dsimp [k]; nlinarith
          omega)
      _ = _ := by simp [N]
  have ⟨c, hc⟩ : ∃ c : Finset A → Bool, c ∉ badAll := by
    by_contra! h; exact hsmall.not_ge (card_le_card fun x _ => h x)
  refine ⟨c, fun X ⟨b, hb⟩ => ?_⟩
  by_contra! hXl
  obtain ⟨Y, hYX, hY⟩ := exists_subset_card_eq hXl
  exact hc (mem_biUnion.2 ⟨(b, Y), mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨subset_univ _, hY⟩⟩,
    mem_filter.2 ⟨mem_univ _, fun e he => hb e (mem_powersetCard.2
      ⟨(mem_powersetCard.1 he).1.trans hYX, (mem_powersetCard.1 he).2⟩)⟩⟩)

theorem OMA.solution : type_of% @Erdos191.erdos_191.variants.three_colours := by
  classical
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 / Real.log 2, fun n => ?_⟩
  let A := ↥(Icc 2 n)
  let j (x : A) := Nat.log 2 (Nat.log 2 (x : ℕ))
  have hbounds (x : A) : 2 ^ 2 ^ j x ≤ (x : ℕ) ∧ (x : ℕ) < 2 ^ 2 ^ (j x + 1) := by
    have hx2 : 2 ≤ (x : ℕ) := (mem_Icc.1 x.2).1
    have hl : 0 < Nat.log 2 (x : ℕ) := Nat.log_pos (by decide) hx2
    exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.pow_log_le_self 2 hl.ne')).trans
        (Nat.pow_log_le_self 2 (by omega)),
      (Nat.lt_pow_succ_log_self (by decide) _).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) _)))⟩
  have hwt {b x : ℕ} (hx : 2 ^ 2 ^ b ≤ x) : 1 / Real.log (x : ℝ) ≤ 1 / ((2 : ℝ) ^ b * Real.log 2) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ 2 ^ b : ℕ)) (by exact_mod_cast hx : ((2 ^ 2 ^ b : ℕ) : ℝ) ≤ (x : ℝ))
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    exact one_div_le_one_div_of_le (by positivity) h1
  have loc (b : ℕ) := small_mono (Fin (2 ^ 2 ^ (b + 1))) (2 ^ (b + 1)) (by simp)
  let lc (b : ℕ) := (loc b).choose
  let idx (b : ℕ) (x : A) : Fin (2 ^ 2 ^ (b + 1)) := ⟨(x : ℕ) % _, Nat.mod_lt _ (by positivity)⟩
  let col (x y : A) : Fin 3 := if j x = j y then if lc (j x) {idx (j x) x, idx (j x) y} then 1 else 0 else 2
  have sym (x y : A) : col x y = col y x := by
    by_cases h : j x = j y
    · unfold col; rw [if_pos h, if_pos h.symm, h, pair_comm]
    · simp [col, h, Ne.symm h]
  refine ⟨Sym2.lift ⟨col, sym⟩, fun X ⟨i, hi⟩ => ?_⟩
  by_cases hc : i = 2
  · have inj : Set.InjOn j (X : Set A) := fun x hx y hy hxy => by
      by_contra hne
      have hm := hc ▸ hi x hx y hy hne
      by_cases hb : lc (j x) {idx (j x) x, idx (j x) y} = true <;> simp [col, hxy, hb] at hm
    have ha : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have hsum : (∑ k ∈ X.image j, (1 / 2 : ℝ) ^ k) ≤ 2 := by
      have hle := (summable_geometric_of_norm_lt_one ha).sum_le_tsum (X.image j) fun _ _ => by positivity
      rw [tsum_geometric_of_norm_lt_one ha] at hle; linarith
    have hle : (∑ x ∈ X, 1 / Real.log ((x : ℕ) : ℝ)) ≤ 2 / Real.log 2 := by
      calc _ ≤ ∑ x ∈ X, (1 / Real.log 2) * (1 / 2 : ℝ) ^ j x := sum_le_sum fun x _ =>
            (hwt (hbounds x).1).trans_eq (by rw [← one_div_mul_one_div_rev]; simp [one_div, inv_pow])
        _ = (1 / Real.log 2) * ∑ k ∈ X.image j, (1 / 2 : ℝ) ^ k := by rw [mul_sum, sum_image inj]
        _ ≤ (1 / Real.log 2) * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by ring
    exact hle.trans_lt (div_lt_div_of_pos_right (by norm_num) hlog)
  · rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp; positivity
    let b := j x₀
    have same (x : A) (hx : x ∈ X) : j x = b := by
      by_cases h : x = x₀
      · simp [b, h]
      · by_contra hne
        exact hc ((hi x hx x₀ hx₀ h).symm.trans (by simp [col, show j x ≠ j x₀ from hne]))
    have inj : Set.InjOn (idx b) (X : Set A) := fun x hx y hy h => Subtype.ext <| by
      have hv := congrArg Fin.val h
      have h1 : (x : ℕ) < 2 ^ 2 ^ (b + 1) := same x hx ▸ (hbounds x).2
      have h2 : (y : ℕ) < 2 ^ 2 ^ (b + 1) := same y hy ▸ (hbounds y).2
      simpa [idx, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hv
    have hMonoY : ∃ t, ∀ e ∈ (X.image (idx b)).powersetCard 2, lc b e = t := by
      refine ⟨decide (i = 1), fun e he => ?_⟩
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 he
      obtain ⟨a, a', haa, rfl⟩ := card_eq_two.1 hcard
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hsub (mem_insert_self a {a'}))
      obtain ⟨y, hy, rfl⟩ := mem_image.1 (hsub (mem_insert_of_mem (mem_singleton_self a')))
      have hm : col x y = i := hi x hx y hy fun h => haa (congrArg (idx b) h)
      unfold col at hm
      rw [if_pos ((same x hx).trans (same y hy).symm), same x hx] at hm
      cases hb : lc b {idx b x, idx b y} <;> simp [hb] at hm <;> subst hm <;> rfl
    have hcard : X.card < 2 * 2 ^ (b + 1) + 3 :=
      (card_image_of_injOn inj).symm ▸ (loc b).choose_spec (X.image (idx b)) hMonoY
    have hsize : (X.card : ℝ) ≤ 7 * (2 : ℝ) ^ b := by
      have : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ] at hcard
      exact_mod_cast (show X.card ≤ 7 * 2 ^ b by omega)
    have hle : (∑ x ∈ X, 1 / Real.log ((x : ℕ) : ℝ)) ≤ 7 / Real.log 2 := by
      calc _ ≤ ∑ _ ∈ X, 1 / ((2 : ℝ) ^ b * Real.log 2) :=
            sum_le_sum fun x hx => hwt (same x hx ▸ (hbounds x).1)
        _ = (X.card : ℝ) * (1 / ((2 : ℝ) ^ b * Real.log 2)) := by simp
        _ ≤ (7 * (2 : ℝ) ^ b) * (1 / ((2 : ℝ) ^ b * Real.log 2)) :=
            mul_le_mul_of_nonneg_right hsize (by positivity)
        _ = _ := by field_simp [hlog.ne', pow_ne_zero b (by norm_num : (2 : ℝ) ≠ 0)]
    exact hle.trans_lt (div_lt_div_of_pos_right (by norm_num) hlog)
