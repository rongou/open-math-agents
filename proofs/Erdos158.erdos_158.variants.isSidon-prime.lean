import FormalConjectures.ErdosProblems.«158»

namespace Erdos158S

open Filter Real Finset
open scoped Classical

private lemma diff_inj {A : Set ℕ} (hA : IsSidon A) {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (heq : b₁ - a₁ = b₂ - a₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases hA b₁ hb₁ b₂ hb₂ a₂ ha₂ a₁ ha₁ (by omega) with ⟨h, h'⟩ | _
  · exact ⟨h'.symm, h⟩
  · omega

private lemma pairs2 (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter fun p => p.1 < p.2).card = S.card * (S.card - 1) := by
  let P := (S ×ˢ S).filter fun p => p.1 < p.2
  let Q := (S ×ˢ S).filter fun p => p.2 < p.1
  have hPQ : P.card = Q.card := card_bij (fun p _ => (p.2, p.1))
    (fun p hp => by simp only [P, Q, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
    (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq => ⟨(q.2, q.1), by simp only [P, Q, mem_filter, mem_product] at hq ⊢; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩)
  have hU : P.card + Q.card = S.offDiag.card := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun _ _ h1 h2 => by omega)]
    congr 1; ext ⟨a, b⟩; simp only [P, Q, mem_union, mem_filter, mem_product, mem_offDiag]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
  rw [offDiag_card] at hU; rw [Nat.mul_sub_left_distrib, mul_one]; change 2 * P.card = _; omega

private noncomputable def sc (A : Set ℕ) (n : ℕ) : ℕ := ((Icc 1 n).filter (· ∈ A)).card

private lemma sc_mul {A : Set ℕ} (hA : IsSidon A) (n : ℕ) : sc A n * (sc A n - 1) ≤ 2 * n := by
  let S := (Icc 1 n).filter (· ∈ A)
  have hP := card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1)
    (s := (S ×ˢ S).filter fun p => p.1 < p.2) (t := Icc 1 n)
    (fun p hp => by simp only [mem_coe, S, mem_filter, mem_product, mem_Icc] at hp ⊢; omega)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      simp only [mem_coe, S, mem_filter, mem_product] at hp₁ hp₂
      exact Prod.ext_iff.2 (diff_inj hA hp₁.1.1.2 hp₁.1.2.2 hp₂.1.1.2 hp₂.1.2.2 hp₁.2 hp₂.2 heq))
  have := pairs2 S; simp at hP; change S.card * (S.card - 1) ≤ 2 * n; omega

private lemma sc_le {A : Set ℕ} (hA : IsSidon A) (n : ℕ) : (sc A n : ℝ) ≤ 2 * √n := by
  have h1 := sc_mul hA n
  have hsq : sc A n ^ 2 ≤ 4 * n := by
    rcases Nat.lt_or_ge (sc A n) 2 with h | h
    · rcases eq_or_ne (sc A n) 0 with h0 | h0
      · simp [h0]
      · have : sc A n = 1 := by omega
        rcases eq_or_ne n 0 with rfl | hn
        · simp [sc] at this
        · rw [this]; omega
    · have : sc A n ≤ 2 * (sc A n - 1) := by omega
      nlinarith
  have : (sc A n : ℝ) ^ 2 ≤ (2 * √n) ^ 2 := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)]; norm_num; exact_mod_cast hsq
  nlinarith [sqrt_nonneg n]

private lemma win_sq {A : Set ℕ} (hA : IsSidon A) {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Icc 1 (r ^ 2), (((Ioc j (j + r)).filter (· ∈ A)).card) ^ 2 ≤ 5 * r ^ 2 := by
  let W j := (Ioc j (j + r)).filter (· ∈ A)
  let P j := (W j ×ˢ W j).filter fun p => p.1 < p.2
  have hP : ∑ j ∈ Icc 1 (r ^ 2), (P j).card ≤ r ^ 2 := by
    rw [← card_sigma]
    have hle := card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ × ℕ => (x.2.2 - x.2.1, x.2.1 - x.1))
      (s := (Icc 1 (r ^ 2)).sigma P) (t := Icc 1 r ×ˢ Icc 1 r)
      (fun x hx => by simp only [mem_coe, mem_sigma, P, W, mem_filter, mem_product, mem_Ioc, mem_Icc] at hx ⊢; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        simp only [mem_coe, mem_sigma, P, W, mem_filter, mem_product, mem_Ioc] at hx₁ hx₂
        have ⟨ha, hb⟩ := diff_inj hA hx₁.2.1.1.2 hx₁.2.1.2.2 hx₂.2.1.1.2 hx₂.2.1.2.2 hx₁.2.2 hx₂.2.2 (congrArg Prod.fst heq)
        have hj : x₁.1 = x₂.1 := by have := congrArg Prod.snd heq; dsimp at this; omega
        cases x₁; cases x₂; simp only at ha hb hj; subst hj; exact congrArg (Sigma.mk _) (Prod.ext ha hb))
    simpa [sq] using hle
  have hL : ∑ j ∈ Icc 1 (r ^ 2), (W j).card ≤ sc A (r ^ 2 + r) * r := by
    rw [← card_sigma]
    simpa [sc] using card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ => (x.2, x.2 - x.1))
      (s := (Icc 1 (r ^ 2)).sigma W) (t := (Icc 1 (r ^ 2 + r)).filter (· ∈ A) ×ˢ Icc 1 r)
      (fun x hx => by simp only [mem_coe, mem_sigma, W, mem_filter, mem_product, mem_Ioc, mem_Icc] at hx ⊢; exact ⟨⟨⟨by omega, by omega⟩, hx.2.2⟩, ⟨by omega, by omega⟩⟩)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        simp only [mem_coe, mem_sigma, W, mem_filter, mem_Ioc] at hx₁ hx₂
        have ha : x₁.2 = x₂.2 := congrArg Prod.fst heq
        have hj : x₁.1 = x₂.1 := by have := congrArg Prod.snd heq; dsimp at this; omega
        cases x₁; cases x₂; simp only at ha hj; subst hj; subst ha; rfl)
  have hcnt : sc A (r ^ 2 + r) ≤ 3 * r := by
    have h1 := sc_mul hA (r ^ 2 + r); have : r ≤ r ^ 2 := Nat.le_self_pow (by decide) r
    by_contra hgt; have := Nat.mul_le_mul (show 3 * r + 1 ≤ sc A (r ^ 2 + r) by omega) (show 3 * r ≤ sc A (r ^ 2 + r) - 1 by omega); nlinarith
  have hsq (j : ℕ) : (W j).card ^ 2 = 2 * (P j).card + (W j).card := by
    have h1 := pairs2 (W j); have h2 := Nat.le_mul_self (W j).card
    change 2 * (P j).card = (W j).card * ((W j).card - 1) at h1
    rw [sq]; rw [Nat.mul_sub_left_distrib, mul_one] at h1; omega
  have hL' : ∑ j ∈ Icc 1 (r ^ 2), (W j).card ≤ 3 * r ^ 2 :=
    hL.trans ((Nat.mul_le_mul_right r hcnt).trans (by rw [mul_assoc, sq]))
  change ∑ j ∈ Icc 1 (r ^ 2), (W j).card ^ 2 ≤ 5 * r ^ 2
  simp_rw [hsq, sum_add_distrib, ← mul_sum]; omega

private lemma harm_Ico (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ (Ico (2 ^ a) (2 ^ b) : Finset ℕ), (1 / (j : ℝ)) ≤ (b - a : ℕ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [← sum_Ico_consecutive _ (Nat.pow_le_pow_right (by decide : 0 < 2) hab) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ b))]
    have hblk : ∑ j ∈ (Ico (2 ^ b) (2 ^ (b + 1)) : Finset ℕ), (1 / (j : ℝ)) ≤ 1 := by
      calc _ ≤ ∑ _j ∈ (Ico (2 ^ b) (2 ^ (b + 1)) : Finset ℕ), (1 / (2 ^ b : ℝ)) :=
            sum_le_sum fun j hj => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.1 hj).1)
        _ = 1 := by rw [sum_const, Nat.card_Ico, show 2 ^ (b + 1) - 2 ^ b = 2 ^ b by rw [pow_succ]; omega, nsmul_eq_mul]; push_cast; field_simp
    have : ((b + 1 - a : ℕ) : ℝ) = (b - a : ℕ) + 1 := by exact_mod_cast (show b + 1 - a = (b - a) + 1 by omega)
    linarith

private lemma abel_Ico (f c : ℕ → ℝ) (a b : ℕ) (hab : a + 1 ≤ b) :
    ∑ t ∈ Ico a b, (f (t + 1) - f t) * c (t + 1) =
      f b * c b - f a * c (a + 1) + ∑ t ∈ Ico (a + 1) b, f t * (c t - c (t + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => rw [Nat.Ico_succ_singleton, sum_singleton, Ico_self, sum_empty]; ring
  | succ b hab ih => rw [sum_Ico_succ_top (by omega), ih, sum_Ico_succ_top hab]; ring

end Erdos158S

theorem OMA.solution : type_of% @Erdos158.erdos_158.variants.isSidon' := by
  open Erdos158S Filter Real Finset in
  intro A _ hA; classical
  let B := Nat.succ '' A
  have hB : IsSidon B := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ he
    rcases hA a ha b hb c hc d hd (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩
    · exact Or.inr ⟨congrArg Nat.succ h1, congrArg Nat.succ h2⟩
  have hnc (n : ℕ) : (A ∩ Set.Iio n).ncard = sc B n := by
    have h1 : B ∩ Set.Icc 1 n = Nat.succ '' (A ∩ Set.Iio n) := by
      ext x; constructor
      · rintro ⟨⟨z, hz, rfl⟩, _, hz'⟩; exact ⟨z, ⟨hz, hz'⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, Nat.succ_pos _, hz'⟩
    rw [← Set.ncard_image_of_injective _ Nat.succ_injective, ← h1, sc, ← Set.ncard_coe_finset]
    congr 1; ext x; simp [Set.mem_Icc]; tauto
  refine lt_of_le_of_lt (b := ENNReal.ofReal 100) ?_ ENNReal.ofReal_lt_top
  apply liminf_le_of_frequently_le'; rw [frequently_atTop]
  intro N₀; by_contra hno; push Not at hno
  have hgt : ∀ n ≥ max N₀ 2, 100 * √n / √(log n) < (sc B n : ℝ) := fun n hn => by
    have hlt := hno n ((le_max_left _ _).trans hn)
    have hltR : (100 : ℝ) < (A ∩ Set.Iio n).ncard * (n : ℝ) ^ (-1 / 2 : ℝ) * log n ^ (1 / 2 : ℝ) := by
      by_contra hle; push Not at hle; exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)
    rw [hnc, show (-1 / 2 : ℝ) = -(1 / 2) by ring, rpow_neg (Nat.cast_nonneg n), ← sqrt_eq_rpow, ← sqrt_eq_rpow] at hltR
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsn : 0 < √n := sqrt_pos.2 (Nat.cast_pos.2 (by omega))
    rw [div_lt_iff₀ (sqrt_pos.2 hlog)]
    have hm := mul_lt_mul_of_pos_right hltR hsn
    have : (sc B n : ℝ) * (√n)⁻¹ * √(log n) * √n = (sc B n : ℝ) * √(log n) := by field_simp
    linarith
  let s : ℕ := max N₀ 6
  have hs6 : 6 ≤ s := le_max_right _ _
  let r : ℕ := 2 ^ s
  have hr_ge : max N₀ 2 ≤ r := by have := Nat.lt_two_pow_self (n := s); have : N₀ ≤ s := le_max_left _ _; omega
  have hr1 : 1 ≤ r := Nat.one_le_two_pow
  have hr2 : r ^ 2 = 2 ^ (2 * s) := by dsimp [r]; rw [← pow_mul, mul_comm]
  have h2r : 2 * r = 2 ^ (s + 1) := by dsimp [r]; rw [pow_succ']
  let W j := (Ioc j (j + r)).filter (· ∈ B)
  have hswap : (r : ℝ) * ∑ a ∈ (Ioc (2 * r) (r ^ 2)).filter (· ∈ B), (1 / √a) ≤
      ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j := by
    have h2 : ∑ j ∈ Icc r (r ^ 2), ∑ a ∈ (Ioc (2 * r) (r ^ 2)).filter (· ∈ B), (if a ∈ W j then 1 / √j else 0) ≤
        ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j := sum_le_sum fun j _ => by
      rw [← sum_filter, ← show ∑ _a ∈ W j, (1 / √j) = ((W j).card : ℝ) / √j by simp [div_eq_mul_inv]]
      exact sum_le_sum_of_subset_of_nonneg (fun _ ha => (mem_filter.1 ha).2) fun _ _ _ => by positivity
    rw [sum_comm] at h2; refine le_trans ?_ h2; rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    simp only [mem_filter, mem_Ioc] at ha
    have hsub : Ico (a - r) a ⊆ (Icc r (r ^ 2)).filter fun j => a ∈ W j := fun j hj => by
      simp only [mem_Ico] at hj; simp only [mem_filter, mem_Icc, W, mem_Ioc]; exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ha.2⟩⟩
    calc (r : ℝ) * (1 / √a) = ∑ _j ∈ Ico (a - r) a, (1 / √a) := by rw [sum_const, Nat.card_Ico, show a - (a - r) = r by omega, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Ico (a - r) a, (1 / √j) := sum_le_sum fun j hj =>
          one_div_le_one_div_of_le (sqrt_pos.2 (Nat.cast_pos.2 (by simp only [mem_Ico] at hj; omega))) (sqrt_le_sqrt (by exact_mod_cast (mem_Ico.1 hj).2.le))
      _ ≤ ∑ j ∈ (Icc r (r ^ 2)).filter fun j => a ∈ W j, (1 / √j) := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = _ := sum_filter _ _
  let c (t : ℕ) : ℝ := 1 / √((2 ^ t : ℕ) : ℝ)
  have hc_step (t : ℕ) : c (t + 1) = c t / √2 := by dsimp [c]; push_cast; rw [pow_succ, sqrt_mul (by positivity)]; field_simp
  have hdyad_aux : ∀ k, s + 1 ≤ k → ∑ t ∈ Ico (s + 1) k, ((sc B (2 ^ (t + 1)) : ℝ) - sc B (2 ^ t)) * c (t + 1) ≤
      ∑ a ∈ (Ioc (2 ^ (s + 1)) (2 ^ k)).filter (· ∈ B), (1 / √a) := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk]
      have hU : (Ioc (2 ^ (s + 1)) (2 ^ (k + 1))).filter (· ∈ B) =
          (Ioc (2 ^ (s + 1)) (2 ^ k)).filter (· ∈ B) ∪ (Ioc (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B) := by
        ext x; simp only [mem_union, mem_filter, mem_Ioc]
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ k)
        by_cases hx : x ∈ B <;> simp [hx]; omega
      rw [hU, sum_union (disjoint_left.2 fun _ h1 h2 => by simp only [mem_filter, mem_Ioc] at h1 h2; omega)]
      refine add_le_add ih ?_
      have hdiff : ((Ioc (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B)).card + sc B (2 ^ k) = sc B (2 ^ (k + 1)) := by
        dsimp [sc]; rw [← card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 => by simp only [mem_filter, mem_Ioc, mem_Icc] at h1 h2; omega)]
        congr 1; ext x; simp only [mem_union, mem_filter, mem_Ioc, mem_Icc]
        have := Nat.one_le_two_pow (n := k); have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ k)
        by_cases hx : x ∈ B <;> simp [hx]; omega
      have hsub_eq : (sc B (2 ^ (k + 1)) : ℝ) - sc B (2 ^ k) = ((Ioc (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B)).card := by
        have : (((Ioc (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B)).card : ℝ) + sc B (2 ^ k) = sc B (2 ^ (k + 1)) := by exact_mod_cast hdiff
        linarith
      rw [hsub_eq, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun a ha => one_div_le_one_div_of_le
        (sqrt_pos.2 (Nat.cast_pos.2 (by simp only [mem_filter, mem_Ioc] at ha; omega)))
        (sqrt_le_sqrt (by exact_mod_cast (mem_Ioc.1 (mem_filter.1 ha).1).2))
  have hdyad := hdyad_aux (2 * s) (by omega); rw [← h2r, ← hr2] at hdyad
  have hlow : 7 * √s ≤ ∑ a ∈ (Ioc (2 * r) (r ^ 2)).filter (· ∈ B), (1 / √a) := by
    have hab := abel_Ico (fun t => (sc B (2 ^ t) : ℝ)) c (s + 1) (2 * s) (by omega)
    have htail : 0 ≤ (sc B (2 ^ (2 * s)) : ℝ) * c (2 * s) := by positivity
    have hhead : (sc B (2 ^ (s + 1)) : ℝ) * c (s + 2) ≤ 2 := by
      have hc2 : c (s + 2) ≤ c (s + 1) := by rw [hc_step]; exact div_le_self (by positivity) (by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num)
      exact (mul_le_mul (sc_le hB _) hc2 (by positivity) (by positivity)).trans_eq (by dsimp [c]; field_simp)
    have hs2 : (4 / 3 : ℝ) ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hterm : ∀ t ∈ Ico (s + 2) (2 * s), 25 / √(2 * (s : ℝ)) ≤ (sc B (2 ^ t) : ℝ) * (c t - c (t + 1)) := fun t ht => by
      simp only [mem_Ico] at ht
      have h1 := hgt (2 ^ t) (hr_ge.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      have hlog : log ((2 ^ t : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
        push_cast; rw [log_pow]
        have hl2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : (t : ℝ) ≤ 2 * s := by exact_mod_cast ht.2.le
        nlinarith [log_pos (by norm_num : (1 : ℝ) < 2)]
      have hlp : 0 < log ((2 ^ t : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < 2 ^ t by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ t by omega); omega))
      have hsc_lo : 100 / √(2 * (s : ℝ)) ≤ (sc B (2 ^ t) : ℝ) * c t := by
        have h2 := (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 100 * √((2 ^ t : ℕ) : ℝ)) (sqrt_pos.2 hlp) (sqrt_le_sqrt hlog)).trans h1.le
        have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ c t)
        have hsimpl : 100 * √((2 ^ t : ℕ) : ℝ) / √(2 * (s : ℝ)) * c t = 100 / √(2 * (s : ℝ)) := by
          dsimp [c]; have : 0 < √((2 ^ t : ℕ) : ℝ) := sqrt_pos.2 (by positivity); field_simp
        linarith
      have hinv : 1 / √2 ≤ 3 / 4 := (div_le_iff₀ (by positivity)).2 (by linarith)
      have hcdiff : (1 / 4 : ℝ) * c t ≤ c t - c (t + 1) := by
        rw [hc_step]; have : c t / √2 ≤ (3 / 4) * c t := by rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right (by simpa using hinv) (by positivity)
        linarith
      have : (1 / 4 : ℝ) * (100 / √(2 * (s : ℝ))) = 25 / √(2 * (s : ℝ)) := by ring
      nlinarith [Nat.cast_nonneg (α := ℝ) (sc B (2 ^ t))]
    have hsum_lo : ((s - 2 : ℕ) : ℝ) * (25 / √(2 * (s : ℝ))) ≤ ∑ t ∈ Ico (s + 2) (2 * s), (sc B (2 ^ t) : ℝ) * (c t - c (t + 1)) := by
      calc _ = ∑ _t ∈ Ico (s + 2) (2 * s), (25 / √(2 * (s : ℝ))) := by rw [sum_const, Nat.card_Ico, show 2 * s - (s + 2) = s - 2 by omega, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum hterm
    have hs_ge : (s : ℝ) / 2 ≤ ((s - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_ofNat]; have : (6 : ℝ) ≤ s := (by exact_mod_cast hs6); linarith
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hstep1 : 8 * √s ≤ ((s - 2 : ℕ) : ℝ) * (25 / √(2 * (s : ℝ))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hs_ge (by positivity : 0 ≤ 25 / √(2 * (s : ℝ))))
      rw [sqrt_mul (by norm_num), div_mul_div_comm, le_div_iff₀ (by positivity)]
      have h2 : √2 < 25 / 16 := by rw [sqrt_lt' (by norm_num)]; norm_num
      have h3 : 8 * √s * (2 * (√2 * √s)) = 16 * √2 * (√s ^ 2) := by ring
      rw [h3, sq_sqrt hs_pos.le]; nlinarith
    have h2le : (2 : ℝ) ≤ √s := by rw [le_sqrt (by norm_num) hs_pos.le]; exact_mod_cast (show 4 ≤ s by omega)
    linarith [hdyad, hab]
  have hL : 7 * (r : ℝ) * √s ≤ ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j := by
    have := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg r); linarith
  have hCS := sum_mul_sq_le_sq_mul_sq (Icc r (r ^ 2)) (fun j => ((W j).card : ℝ)) (fun j => 1 / √j)
  have hlhs : ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) * (1 / √j) = ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j := sum_congr rfl fun _ _ => by ring
  have hrhs : ∑ j ∈ Icc r (r ^ 2), (1 / √j) ^ 2 = ∑ j ∈ Icc r (r ^ 2), (1 / (j : ℝ)) := sum_congr rfl fun j _ => by rw [div_pow, one_pow, sq_sqrt (Nat.cast_nonneg j)]
  rw [hlhs, hrhs] at hCS
  have hsq_b : ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) ^ 2 ≤ 5 * (r : ℝ) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc hr1 le_rfl) fun _ _ _ => sq_nonneg _).trans (by exact_mod_cast win_sq hB hr1)
  have hharm_b : ∑ j ∈ Icc r (r ^ 2), (1 / (j : ℝ)) ≤ 2 * (s : ℝ) := by
    rw [show Icc r (r ^ 2) = insert (r ^ 2) (Ico r (r ^ 2)) by ext x; simp only [mem_Icc, mem_insert, mem_Ico]; have : r ≤ r ^ 2 := Nat.le_self_pow (by decide) r; omega, sum_insert (by simp)]
    have h1 := harm_Ico s (2 * s) (by omega); rw [← hr2] at h1
    have h2 : (1 : ℝ) / (r ^ 2 : ℕ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ r ^ 2 by nlinarith)) (by positivity)
    have h3 : ((2 * s - s : ℕ) : ℝ) = s := by exact_mod_cast (show 2 * s - s = s by omega)
    have : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    linarith
  have hLHS2 : 49 * (r : ℝ) ^ 2 * s ≤ (∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hL 2
    have h2 : (7 * (r : ℝ) * √s) ^ 2 = 49 * (r : ℝ) ^ 2 * s := by rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg s)]; ring
    linarith
  have hRHS2 := mul_le_mul hsq_b hharm_b (sum_nonneg fun _ _ => by positivity) (by positivity)
  have hpos_rs : 0 < (r : ℝ) ^ 2 * s := by have : (0 : ℝ) < r := Nat.cast_pos.2 (by omega); have : (0 : ℝ) < s := Nat.cast_pos.2 (by omega); positivity
  nlinarith
