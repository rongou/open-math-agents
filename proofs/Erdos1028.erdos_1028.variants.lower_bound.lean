import FormalConjectures.ErdosProblems.«1028»

/-! Shorter proof of Erdős [Er63d] lower bound `n / 4 ≤ H n` for `n ≥ 128`. -/

open Filter Finset

private def g (f : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ := if x < y then f x y else f y x
private def s (f : ℕ → ℕ → ℤ) (X : Finset ℕ) : ℤ := ∑ x ∈ X, ∑ y ∈ X.filter (x < ·), f x y

private lemma s_insert (f : ℕ → ℕ → ℤ) {X : Finset ℕ} {b : ℕ} (hb : b ∉ X) :
    s f (insert b X) = s f X + ∑ x ∈ X, g f b x := by
  simp only [s, sum_insert hb, filter_insert, lt_irrefl, ↓reduceIte]
  have h1 : ∀ x ∈ X, ∑ y ∈ (if x < b then insert b (X.filter (x < ·)) else X.filter (x < ·)), f x y =
      ∑ y ∈ X.filter (x < ·), f x y + if x < b then f x b else 0 := fun x _ => by
    split_ifs <;> simp [sum_insert (by simp [hb] : b ∉ X.filter (x < ·)), add_comm]
  rw [sum_congr rfl h1, sum_add_distrib]
  have h3 : ∑ x ∈ X, g f b x = ∑ y ∈ X.filter (b < ·), f b y + ∑ x ∈ X, if x < b then f x b else 0 := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have : x ≠ b := fun h => hb (h ▸ hx)
    unfold g; split_ifs <;> first | (exfalso; omega) | simp
  linarith

private lemma s_union (f : ℕ → ℕ → ℤ) (R T : Finset ℕ) (h : Disjoint R T) :
    s f (R ∪ T) = s f R + s f T + ∑ t ∈ T, ∑ r ∈ R, g f t r := by
  induction T using Finset.induction_on with
  | empty => simp [s]
  | insert t T ht ih =>
    have hR : t ∉ R := fun hr => disjoint_left.1 h hr (mem_insert_self t T)
    have hd := disjoint_of_subset_right (subset_insert t T) h
    rw [union_insert, s_insert f (by simp [hR, ht]), ih hd, s_insert f ht, sum_insert ht, sum_union hd]
    ring

private lemma mono {f : ℕ → ℕ → ℤ} (hf : ∀ x y, f x y = 1 ∨ f x y = -1) :
    ∀ k c (A : Finset ℕ), 2 ^ k * (c + 1) ≤ A.card →
      ∃ F B : Finset ℕ, F ⊆ A ∧ F.card = k ∧ B ⊆ A ∧ Disjoint F B ∧ c ≤ B.card ∧
        ∀ x ∈ F, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ b ∈ B, g f x b = σ
  | 0, c, A, hA => ⟨∅, A, empty_subset _, rfl, subset_refl _, disjoint_empty_left _, by simp at hA; omega, by simp⟩
  | k + 1, c, A, hA => by
    obtain ⟨F, B, hFA, hFc, hBA, hFB, hBc, hm⟩ := mono hf k (2 * c + 1) A
      (by have heq : 2 ^ (k + 1) * (c + 1) = 2 ^ k * (2 * c + 1 + 1) := by ring
          omega)
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < B.card by omega)
    have hcard : (B.erase x).card + 1 = B.card := card_erase_add_one hx
    have hsplit := card_filter_add_card_filter_not (s := B.erase x) (fun b => g f x b = 1)
    have step : ∀ B' ⊆ B.erase x, c ≤ B'.card → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → (∀ b ∈ B', g f x b = σ) →
        ∃ F B : Finset ℕ, F ⊆ A ∧ F.card = k + 1 ∧ B ⊆ A ∧ Disjoint F B ∧ c ≤ B.card ∧
          ∀ x ∈ F, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ b ∈ B, g f x b = σ := fun B' hB' hc σ hσ hxσ =>
      have hB'B := hB'.trans (erase_subset x B)
      ⟨insert x F, B', insert_subset (hBA hx) hFA,
        by rw [card_insert_of_notMem (fun h => disjoint_left.1 hFB h hx), hFc],
        hB'B.trans hBA, disjoint_insert_left.2 ⟨fun h => notMem_erase x B (hB' h),
          disjoint_of_subset_right hB'B hFB⟩, hc, fun y hy => by
        rcases mem_insert.1 hy with rfl | hy
        · exact ⟨σ, hσ, hxσ⟩
        · obtain ⟨τ, hτ, hyτ⟩ := hm y hy; exact ⟨τ, hτ, fun b hb => hyτ b (hB'B hb)⟩⟩
    by_cases h1 : c ≤ ((B.erase x).filter (g f x · = 1)).card
    · exact step _ (filter_subset _ _) h1 1 (Or.inl rfl) fun b hb => (mem_filter.1 hb).2
    · exact step ((B.erase x).filter (fun b => ¬ g f x b = 1)) (filter_subset _ _) (by omega) (-1) (Or.inr rfl) fun b hb => by
        have hg : g f x b = 1 ∨ g f x b = -1 := by unfold g; split_ifs <;> exact hf _ _
        exact hg.resolve_left (mem_filter.1 hb).2

theorem OMA.solution : type_of% @Erdos1028.erdos_1028.variants.lower_bound := by
  refine eventually_atTop.2 ⟨128, fun n hn => ?_⟩
  have hne : {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Icc 1 n, Erdos1028.imbalance f X ≤ (m : ℤ)}.Nonempty :=
    ⟨(Icc 1 n).powerset.sup fun X => (Erdos1028.imbalance (fun _ _ => 1) X).toNat,
      fun _ _ => 1, fun _ _ => Or.inl rfl, fun X hX => (Int.self_le_toNat _).trans
        (Nat.cast_le.2 (le_sup (f := fun X => (Erdos1028.imbalance (fun _ _ => 1) X).toNat) (mem_powerset.2 hX)))⟩
  obtain ⟨f, hf, hm⟩ := Nat.sInf_mem hne
  have gpm (x y : ℕ) : g f x y = 1 ∨ g f x y = -1 := by unfold g; split_ifs <;> exact hf _ _
  obtain ⟨F, B, hFA, hFc, hBA, hFB, hBc, hmono⟩ := mono hf 5 3 (Icc 1 n) (by rw [Nat.card_Icc]; omega)
  obtain ⟨R, hRB, hRc⟩ := exists_subset_card_eq hBc
  have hRI := hRB.trans hBA
  set U := Icc 1 n \ R
  set e : ℕ → ℤ := fun x => ∑ r ∈ R, g f x r
  have hFU : F ⊆ U := fun x hx => mem_sdiff.2 ⟨hFA hx, fun hr => disjoint_left.1 hFB hx (hRB hr)⟩
  obtain ⟨a, b, c, hab, hac, hbc, hRabc⟩ := card_eq_three.1 hRc
  have hsR : |s f R| ≤ 3 := by
    rw [hRabc, s_insert f (by simp [hab, hac]), s_insert f (by simp [hbc]),
      show s f {c} = 0 by simp [s, filter_singleton], sum_singleton, sum_insert (by simp [hbc]), sum_singleton]
    rcases gpm b c with h1 | h1 <;> rcases gpm a b with h2 | h2 <;> rcases gpm a c with h3 | h3 <;>
      simp [h1, h2, h3]
  have he1 (x : ℕ) : 1 ≤ |e x| := by
    simp only [e, hRabc]
    rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
    rcases gpm x a with h1 | h1 <;> rcases gpm x b with h2 | h2 <;> rcases gpm x c with h3 | h3 <;>
      (rw [h1, h2, h3]; norm_num)
  have hF3 : ∑ x ∈ F, |e x| = 15 := by
    have h3 : ∀ x ∈ F, |e x| = 3 := fun x hx => by
      obtain ⟨σ, hσ, hxσ⟩ := hmono x hx
      have heσ : e x = 3 * σ := by
        simp only [e, sum_congr rfl fun r hr => hxσ r (hRB hr), sum_const, hRc]; ring
      rw [heσ]; rcases hσ with rfl | rfl <;> norm_num
    rw [sum_congr rfl h3, sum_const, hFc]; norm_num
  have hsumU : (n : ℤ) + 7 ≤ ∑ x ∈ U, |e x| := by
    have h1 : (U \ F).card + 5 + 3 = n := by
      have hc1 := card_sdiff_add_card_eq_card hFU
      have hc2 := card_sdiff_add_card_eq_card hRI
      rw [Nat.card_Icc, hRc] at hc2; rw [hFc] at hc1; change (U \ F).card + 5 = U.card at hc1
      change U.card + 3 = n + 1 - 1 at hc2; omega
    have h2 : ((U \ F).card : ℤ) ≤ ∑ x ∈ U \ F, |e x| := by
      simpa using sum_le_sum fun x (_ : x ∈ U \ F) => he1 x
    rw [← sum_sdiff hFU, hF3]; omega
  have bnd : ∀ T ⊆ U, |∑ x ∈ T, e x| ≤ 2 * (Erdos1028.H n : ℤ) + 3 := fun T hT => by
    have hTI := hT.trans sdiff_subset
    have hu := s_union f R T (disjoint_right.2 fun x hx hr => (mem_sdiff.1 (hT hx)).2 hr)
    have h1 : |s f (R ∪ T)| ≤ Erdos1028.H n := hm _ (union_subset hRI hTI)
    have h2 : |s f T| ≤ Erdos1028.H n := hm _ hTI
    rw [show ∑ x ∈ T, e x = s f (R ∪ T) - s f R - s f T by linarith]
    have := abs_sub (s f (R ∪ T) - s f R) (s f T); have := abs_sub (s f (R ∪ T)) (s f R); linarith
  have hsplit : ∑ x ∈ U, |e x| = ∑ x ∈ U.filter (0 < e ·), e x - ∑ x ∈ U.filter (¬ 0 < e ·), e x := by
    rw [← sum_filter_add_sum_filter_not U (0 < e ·), sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun x hx => abs_of_pos (mem_filter.1 hx).2
    · exact sum_congr rfl fun x hx => abs_of_nonpos (not_lt.1 (mem_filter.1 hx).2)
  have bp := abs_le.1 (bnd (U.filter (0 < e ·)) (filter_subset _ _))
  have bm := abs_le.1 (bnd (U.filter (¬ 0 < e ·)) (filter_subset _ _))
  have hnat : (n : ℝ) ≤ 4 * (Erdos1028.H n : ℝ) := by exact_mod_cast (by linarith : (n : ℤ) ≤ 4 * Erdos1028.H n)
  linarith
