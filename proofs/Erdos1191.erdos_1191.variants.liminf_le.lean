import FormalConjectures.ErdosProblems.«1191»

/-! Shorter proof of Erdős 1191 (liminf upper bound) via dyadic summation by parts. -/

namespace P

open Filter Real Finset Nat Prod
open scoped Classical

private lemma pr {n : ℕ} (hx : n > 0) {i : ℕ} : ∀ {j}, i ≤ j → n^i ≤ n^j :=
  Nat.pow_le_pow_right hx

private lemma sd {A : Set ℕ} (B : IsSidon A) {a₁ b₁ a₂ b₂ : ℕ}
    (y₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (y₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (e : b₁ - a₁ = b₂ - a₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases B b₁ hb₁ b₂ hb₂ a₂ y₂ a₁ y₁ (by omega) with ⟨hb, y⟩ | ⟨_, _⟩
  · exact ⟨y.symm, hb⟩
  · omega

private lemma cp (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter fun p => p.1 < p.2).card = S.card * (S.card - 1) := by
  let P := (S ×ˢ S).filter fun p => p.1 < p.2
  let Q := (S ×ˢ S).filter fun p => p.2 < p.1
  have d : Disjoint P Q := disjoint_filter.2 fun _ _ H K => by omega
  have u : P ∪ Q = S.offDiag := by
    ext ⟨a, b⟩; simp only [P, Q, mem_union, mem_filter, mem_product, mem_offDiag]
    by_cases y : a ∈ S <;> by_cases hb : b ∈ S <;> simp [y, hb]
  have J : P.card = Q.card := card_bij (fun p _ => (p.2, p.1))
    (fun p hp => by simp only [P, Q, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
    (fun _ _ _ _ h => Prod.ext (congrArg snd h) (congrArg fst h))
    (fun q o => ⟨(q.2, q.1), by simp only [P, Q, mem_filter, mem_product] at o ⊢; exact ⟨⟨o.1.2, o.1.1⟩, o.2⟩, rfl⟩)
  have i : P.card + Q.card = S.offDiag.card := by rw [← card_union_of_disjoint d, u]
  have hoff := offDiag_card S
  change 2 * P.card = S.card * (S.card - 1)
  rw [Nat.mul_sub_left_distrib, mul_one]; omega

private noncomputable def q (A : Set ℕ) (n : ℕ) : ℕ := ((Icc 1 n).filter (· ∈ A)).card

private lemma sm {A : Set ℕ} (B : IsSidon A) (n : ℕ) :
    q A n * (q A n - 1) ≤ 2 * n := by
  let S := (Icc 1 n).filter (· ∈ A)
  let P := (S ×ˢ S).filter fun p => p.1 < p.2
  have g : P.card ≤ n := by
    have l := card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1)
      (s := P) (t := Icc 1 n)
      (fun p hp => by simp only [mem_coe, P, S, mem_filter, mem_product, mem_Icc] at hp ⊢; omega)
      (fun p₁ hp₁ p₂ hp₂ e => by
        simp only [mem_coe, P, S, mem_filter, mem_product] at hp₁ hp₂
        have ⟨H, K⟩ := sd B hp₁.1.1.2 hp₁.1.2.2 hp₂.1.1.2 hp₂.1.2.2 hp₁.2 hp₂.2 e
        exact Prod.ext H K)
    simpa using l
  have j : 2 * P.card = S.card * (S.card - 1) := cp S
  change S.card * (S.card - 1) ≤ 2 * n; omega

private lemma sl {A : Set ℕ} (B : IsSidon A) (n : ℕ) (hn : 1 ≤ n) :
    (q A n : ℝ) ≤ 2 * √n := by
  have H := sm B n
  have hsq : q A n ^ 2 ≤ 4 * n := by
    rcases lt_or_ge (q A n) 2 with h | h
    · nlinarith
    · have : q A n ≤ 2 * (q A n - 1) := by omega
      nlinarith
  have hsqR : (q A n : ℝ) ^ 2 ≤ (2 * √n) ^ 2 := by
    rw [mul_pow, sq_sqrt (cast_nonneg n)]; norm_num; exact_mod_cast hsq
  nlinarith [sqrt_nonneg n]

private lemma ws {A : Set ℕ} (B : IsSidon A) {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Icc 1 (r ^ 2), (((Ioc j (j + r)).filter (· ∈ A)).card) ^ 2 ≤ 5 * r ^ 2 := by
  let W j := (Ioc j (j + r)).filter (· ∈ A)
  let P j := (W j ×ˢ W j).filter fun p => p.1 < p.2
  have g : ∑ j ∈ Icc 1 (r ^ 2), (P j).card ≤ r ^ 2 := by
    rw [← card_sigma]
    have l := card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ × ℕ => (x.2.2 - x.2.1, x.2.1 - x.1))
      (s := (Icc 1 (r ^ 2)).sigma P) (t := Icc 1 r ×ˢ Icc 1 r)
      (fun x z => by
        simp only [mem_coe, mem_sigma, P, W, mem_filter, mem_product, mem_Ioc, mem_Icc] at z ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
      (fun x₁ z₁ x₂ z₂ e => by
        simp only [mem_coe, mem_sigma, P, W, mem_filter, mem_product, mem_Ioc] at z₁ z₂
        have ⟨y, hb⟩ := sd B z₁.2.1.1.2 z₁.2.1.2.2 z₂.2.1.1.2 z₂.2.1.2.2
          z₁.2.2 z₂.2.2 (congrArg fst e)
        have hj : x₁.1 = x₂.1 := by
          have hshift : x₁.2.1 - x₁.1 = x₂.2.1 - x₂.1 := congrArg snd e; omega
        cases x₁; cases x₂; simp only at y hb hj; subst hj; exact congrArg (Sigma.mk _) (Prod.ext y hb))
    simpa [sq] using l
  have hL : ∑ j ∈ Icc 1 (r ^ 2), (W j).card ≤ q A (r ^ 2 + r) * r := by
    rw [← card_sigma]
    let S := (Icc 1 (r ^ 2 + r)).filter (· ∈ A)
    have l := card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ => (x.2, x.2 - x.1))
      (s := (Icc 1 (r ^ 2)).sigma W) (t := S ×ˢ Icc 1 r)
      (fun x z => by
        simp only [mem_coe, mem_sigma, W, S, mem_filter, mem_product, mem_Ioc, mem_Icc] at z ⊢
        exact ⟨⟨⟨by omega, by omega⟩, z.2.2⟩, ⟨by omega, by omega⟩⟩)
      (fun x₁ z₁ x₂ z₂ e => by
        simp only [mem_coe, mem_sigma, W, mem_filter, mem_Ioc] at z₁ z₂
        have y : x₁.2 = x₂.2 := congrArg fst e
        have hj : x₁.1 = x₂.1 := by
          have hshift : x₁.2 - x₁.1 = x₂.2 - x₂.1 := congrArg snd e; omega
        cases x₁; cases x₂; simp only at y hj; subst hj; subst y; rfl)
    simpa [q, S] using l
  have hcnt : q A (r ^ 2 + r) ≤ 3 * r := by
    have H := sm B (r ^ 2 + r)
    have hr2 : r ≤ r ^ 2 := le_self_pow (by decide) r
    by_contra hgt
    have : (3 * r + 1) * (3 * r) ≤ q A (r ^ 2 + r) * (q A (r ^ 2 + r) - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hsq : ∀ j, (W j).card ^ 2 = 2 * (P j).card + (W j).card := fun j => by
    have H := cp (W j); have K := le_mul_self (W j).card
    change 2 * (P j).card = (W j).card * ((W j).card - 1) at H
    rw [sq]; rw [Nat.mul_sub_left_distrib, mul_one] at H; omega
  change ∑ j ∈ Icc 1 (r ^ 2), (W j).card ^ 2 ≤ 5 * r ^ 2
  simp_rw [hsq, sum_add_distrib, ← mul_sum]
  have : ∑ j ∈ Icc 1 (r ^ 2), (W j).card ≤ 3 * r ^ 2 := by
    calc _ ≤ q A (r ^ 2 + r) * r := hL
      _ ≤ (3 * r) * r := mul_le_mul_right r hcnt
      _ = 3 * r ^ 2 := by ring
  omega

private lemma dh (s : ℕ) :
    ∑ j ∈ (Icc (2 ^ s) (2 ^ (2 * s)) : Finset ℕ), (1 / (j : ℝ)) ≤ s + 1 := by
  have H : Icc (2 ^ s) (2 ^ (2 * s)) = insert (2 ^ (2 * s)) (Ico (2 ^ s) (2 ^ (2 * s))) := by
    ext x; simp only [mem_Icc, mem_insert, mem_Ico]; have : 2 ^ s ≤ 2 ^ (2 * s) := pr (by decide) (by omega); omega
  rw [H, sum_insert (by simp)]
  have hlast : (1 : ℝ) / (2 ^ (2 * s) : ℕ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast one_le_pow (2 * s) 2 (by decide)) (by positivity)
  have U : Ico (2 ^ s) (2 ^ (2 * s)) = (Ico s (2 * s)).biUnion fun t => Ico (2 ^ t) (2 ^ (t + 1)) := by
    ext x; simp only [mem_Ico, mem_biUnion]
    constructor
    · intro ⟨hlo, hhi⟩
      have hx0 : x ≠ 0 := by have := one_le_pow s 2 (by decide); omega
      refine ⟨Nat.log 2 x, ⟨le_log_of_pow_le (by decide) hlo,
        (log_lt_iff_lt_pow (by decide) hx0).2 hhi⟩,
        pow_log_le_self 2 hx0,
        lt_pow_succ_log_self (by decide) x⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, hx1, hx2⟩
      exact ⟨(pr (by decide) ht1).trans hx1,
        hx2.trans_le (pr (by decide) (by omega))⟩
  have d : ((Ico s (2 * s)) : Set ℕ).PairwiseDisjoint fun t => Ico (2 ^ t) (2 ^ (t + 1)) := fun a _ b _ k => by
    rw [Function.onFun, disjoint_left]; intro x y hb; simp only [mem_Ico] at y hb
    rcases lt_or_gt_of_ne k with h | h
    · have : 2 ^ (a + 1) ≤ 2 ^ b := pr (by decide) h; omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := pr (by decide) h; omega
  have hblk : ∀ t ∈ Ico s (2 * s), ∑ j ∈ (Ico (2 ^ t) (2 ^ (t + 1)) : Finset ℕ), (1 / (j : ℝ)) ≤ 1 := fun t _ => by
    calc ∑ j ∈ (Ico (2 ^ t) (2 ^ (t + 1)) : Finset ℕ), (1 / (j : ℝ))
        ≤ ∑ _j ∈ (Ico (2 ^ t) (2 ^ (t + 1)) : Finset ℕ), (1 / (2 ^ t : ℝ)) :=
          sum_le_sum fun j hj => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.1 hj).1)
      _ = 1 := by
          rw [sum_const, card_Ico, show 2 ^ (t + 1) - 2 ^ t = 2 ^ t by rw [pow_succ]; omega, nsmul_eq_mul]
          push_cast; field_simp
  rw [U, sum_biUnion d]
  have hsum : ∑ t ∈ Ico s (2 * s), ∑ j ∈ (Ico (2 ^ t) (2 ^ (t + 1)) : Finset ℕ), (1 / (j : ℝ)) ≤ s := by
    calc _ ≤ ∑ _t ∈ Ico s (2 * s), (1 : ℝ) := sum_le_sum hblk
      _ = s := by rw [sum_const, card_Ico, show 2 * s - s = s by omega, nsmul_eq_mul, mul_one]
  linarith

private lemma ai (f c : ℕ → ℝ) (a b : ℕ) (k : a + 1 ≤ b) :
    ∑ t ∈ Ico a b, (f (t + 1) - f t) * c (t + 1) =
      f b * c b - f a * c (a + 1) + ∑ t ∈ Ico (a + 1) b, f t * (c t - c (t + 1)) := by
  induction b, k using le_induction with
  | base =>
    have H : Ico a (a + 1) = {a} := by ext x; simp only [mem_Ico, mem_singleton]; omega
    rw [H, sum_singleton, Ico_self, sum_empty]; ring
  | succ b k ih =>
    have H : Ico a (b + 1) = insert b (Ico a b) := by ext x; simp only [mem_Ico, mem_insert]; omega
    have K : Ico (a + 1) (b + 1) = insert b (Ico (a + 1) b) := by ext x; simp only [mem_Ico, mem_insert]; omega
    rw [H, sum_insert (by simp), ih, K, sum_insert (by simp)]; ring

end P

theorem OMA.solution : type_of% @Erdos1191.erdos_1191.variants.liminf_le := by
  open P Filter Real Finset Nat in
  intro A _ B
  classical
  have hnc (n : ℕ) : (A ∩ Set.Icc 1 n).ncard = q A n := by
    rw [q, ← Set.ncard_coe_finset]
    congr 1; ext x; simp only [mem_coe, mem_filter, mem_Icc, Set.mem_inter_iff, Set.mem_Icc]; tauto
  refine ⟨100, by norm_num, ?_⟩
  apply Filter.liminf_le_of_frequently_le'
  rw [Filter.frequently_atTop]
  intro N₀; by_contra hno; push Not at hno
  have hgt : ∀ n ≥ max N₀ 2, 100 * √n / √(Real.log n) < (q A n : ℝ) := fun n hn => by
    have hlt := hno n (le_trans (le_max_left _ _) hn)
    have hltR : (100 : ℝ) < (A ∩ Set.Icc 1 n).ncard / (n : ℝ) ^ (1 / 2 : ℝ) * Real.log n ^ (1 / 2 : ℝ) := by
      by_contra l; push Not at l; exact hlt.not_ge (ENNReal.ofReal_le_ofReal l)
    rw [hnc, ← sqrt_eq_rpow, ← sqrt_eq_rpow] at hltR
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hlog : 0 < Real.log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsn : 0 < √n := sqrt_pos.2 (cast_pos.2 (by omega))
    have hsl : 0 < √(Real.log n) := sqrt_pos.2 hlog
    rw [div_lt_iff₀ hsl]
    have hm := mul_lt_mul_of_pos_right hltR hsn
    have e : (q A n : ℝ) / √n * √(Real.log n) * √n = (q A n : ℝ) * √(Real.log n) := by field_simp
    linarith
  let s : ℕ := max N₀ 6
  have hs6 : 6 ≤ s := le_max_right _ _
  let r : ℕ := 2 ^ s
  have hr_ge : max N₀ 2 ≤ r := by
    have H : s < 2 ^ s := Nat.lt_two_pow_self
    have : N₀ ≤ s := le_max_left _ _
    omega
  have hr1 : 1 ≤ r := by omega
  have hr2_eq : r ^ 2 = 2 ^ (2 * s) := by dsimp [r]; rw [← pow_mul, mul_comm]
  have h2r_eq : 2 * r = 2 ^ (s + 1) := by dsimp [r]; rw [Nat.pow_succ']
  let W j := (Ioc j (j + r)).filter (· ∈ A)
  have hswap : (r : ℝ) * ∑ a ∈ (Ioc (2 * r) (r ^ 2)).filter (· ∈ A), (1 / √a) ≤
      ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j := by
    have H : ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j =
        ∑ j ∈ Icc r (r ^ 2), ∑ a ∈ W j, (1 / √j) := sum_congr rfl fun j _ => by simp [div_eq_mul_inv]
    rw [H]
    have K : ∑ j ∈ Icc r (r ^ 2), ∑ a ∈ (Ioc (2 * r) (r ^ 2)).filter (· ∈ A), (if a ∈ W j then 1 / √j else 0) ≤
        ∑ j ∈ Icc r (r ^ 2), ∑ a ∈ W j, (1 / √j) := sum_le_sum fun j _ => by
      rw [← sum_filter]; exact sum_le_sum_of_subset_of_nonneg (fun a y => (mem_filter.1 y).2) (fun _ _ _ => by positivity)
    rw [sum_comm] at K; refine le_trans ?_ K; rw [mul_sum]
    refine sum_le_sum fun a y => ?_
    simp only [mem_filter, mem_Ioc] at y
    have hsub : Ico (a - r) a ⊆ (Icc r (r ^ 2)).filter fun j => a ∈ W j := fun j hj => by
      simp only [mem_Ico] at hj; simp only [mem_filter, mem_Icc, W, mem_Ioc]; exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, y.2⟩⟩
    calc (r : ℝ) * (1 / √a)
        = ∑ _j ∈ Ico (a - r) a, (1 / √a) := by rw [sum_const, card_Ico, show a - (a - r) = r by omega, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Ico (a - r) a, (1 / √j) := sum_le_sum fun j hj =>
          one_div_le_one_div_of_le (sqrt_pos.2 (cast_pos.2 (by simp only [mem_Ico] at hj; omega)))
            (sqrt_le_sqrt (by exact_mod_cast (mem_Ico.1 hj).2.le))
      _ ≤ ∑ j ∈ (Icc r (r ^ 2)).filter fun j => a ∈ W j, (1 / √j) := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = _ := by rw [sum_filter]
  let c (t : ℕ) : ℝ := 1 / √((2 ^ t : ℕ) : ℝ)
  have hc_step (t : ℕ) : c (t + 1) = c t / √2 := by
    dsimp [c]; push_cast; rw [pow_succ, sqrt_mul (by positivity)]; field_simp
  have V : ∑ t ∈ Ico (s + 1) (2 * s), ((q A (2 ^ (t + 1)) : ℝ) - q A (2 ^ t)) * c (t + 1) ≤
      ∑ a ∈ (Ioc (2 * r) (r ^ 2)).filter (· ∈ A), (1 / √a) := by
    have U : (Ioc (2 * r) (r ^ 2)).filter (· ∈ A) =
        (Ico (s + 1) (2 * s)).biUnion fun t => (Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ A) := by
      ext a; simp only [mem_filter, mem_Ioc, mem_biUnion, mem_Ico, h2r_eq, hr2_eq]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, haA⟩
        have hpos : 0 < a - 1 := by have := pr (by decide : 1 ≤ 2) (show 1 ≤ s + 1 by omega); omega
        refine ⟨Nat.log 2 (a - 1), ⟨le_log_of_pow_le (by decide) (by omega),
          (log_lt_iff_lt_pow (by decide) (by omega)).2 (by omega)⟩,
          ⟨by have := pow_log_le_self 2 (by omega : a - 1 ≠ 0); omega,
           by have := lt_pow_succ_log_self (by decide : 1 < 2) (a - 1); omega⟩, haA⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, ⟨ha1, ha2⟩, haA⟩
        exact ⟨⟨(pr (by decide) ht1).trans_lt ha1,
          ha2.trans (pr (by decide) (by omega))⟩, haA⟩
    have d : ((Ico (s + 1) (2 * s)) : Set ℕ).PairwiseDisjoint fun t => (Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ A) :=
      fun a _ b _ k => by
        rw [Function.onFun, disjoint_left]; intro x y hb; simp only [mem_filter, mem_Ioc] at y hb
        rcases lt_or_gt_of_ne k with h | h
        · have := pr (by decide : 1 ≤ 2) h; omega
        · have := pr (by decide : 1 ≤ 2) h; omega
    rw [U, sum_biUnion d]
    refine sum_le_sum fun t ht => ?_
    have hdiff : ((Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ A)).card + q A (2 ^ t) = q A (2 ^ (t + 1)) := by
      dsimp [q]
      rw [← card_union_of_disjoint (Finset.disjoint_left.2 fun x hx1 hx2 => by
        simp only [mem_filter, mem_Ioc, mem_Icc] at hx1 hx2; omega)]
      congr 1; ext x; simp only [mem_union, mem_filter, mem_Ioc, mem_Icc]
      have H := one_le_pow t 2 (by decide)
      have K := pr (by decide : 1 ≤ 2) (le_succ t)
      by_cases hxA : x ∈ A <;> simp [hxA]; omega
    have Z : (q A (2 ^ (t + 1)) : ℝ) - q A (2 ^ t) = ((Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ A)).card := by
      have : (((Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ A)).card : ℝ) + q A (2 ^ t) = q A (2 ^ (t + 1)) := by exact_mod_cast hdiff
      linarith
    rw [Z]
    calc (((Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ A)).card : ℝ) * c (t + 1)
        = ∑ _a ∈ (Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ A), c (t + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ (Ioc (2 ^ t) (2 ^ (t + 1))).filter (· ∈ A), (1 / √a) := sum_le_sum fun a y =>
          one_div_le_one_div_of_le (sqrt_pos.2 (cast_pos.2 (by simp only [mem_filter, mem_Ioc] at y; omega)))
            (sqrt_le_sqrt (by exact_mod_cast (mem_Ioc.1 (mem_filter.1 y).1).2))
  have hlow : 7 * √s ≤ ∑ a ∈ (Ioc (2 * r) (r ^ 2)).filter (· ∈ A), (1 / √a) := by
    have k := ai (fun t => (q A (2 ^ t) : ℝ)) c (s + 1) (2 * s) (by omega)
    have htail : 0 ≤ (q A (2 ^ (2 * s)) : ℝ) * c (2 * s) := by positivity
    have hhead : (q A (2 ^ (s + 1)) : ℝ) * c (s + 2) ≤ 2 := by
      have H := sl B (2 ^ (s + 1)) (one_le_pow _ _ (by decide))
      have hc2 : c (s + 2) ≤ c (s + 1) := by
        rw [hc_step]; exact div_le_self (by positivity) (by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num)
      calc (q A (2 ^ (s + 1)) : ℝ) * c (s + 2) ≤ (2 * √((2 ^ (s + 1) : ℕ) : ℝ)) * c (s + 1) :=
            mul_le_mul H hc2 (by positivity) (by positivity)
        _ = 2 := by dsimp [c]; field_simp
    have R : ∀ t ∈ Ico (s + 2) (2 * s), 25 / √(2 * (s : ℝ)) ≤ (q A (2 ^ t) : ℝ) * (c t - c (t + 1)) := fun t ht => by
      simp only [mem_Ico] at ht
      have hge : max N₀ 2 ≤ 2 ^ t := hr_ge.trans (pr (by decide) (by omega))
      have H := hgt (2 ^ t) hge
      have hlog : Real.log ((2 ^ t : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
        push_cast; rw [Real.log_pow]
        have hl2 : Real.log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hts : (t : ℝ) ≤ 2 * s := by exact_mod_cast ht.2.le
        nlinarith [log_pos (by norm_num : (1 : ℝ) < 2)]
      have hlog_pos : 0 < Real.log ((2 ^ t : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < 2 ^ t by have := pr (by decide : 1 ≤ 2) (show 1 ≤ t by omega); omega))
      have hsc_lo : 100 / √(2 * (s : ℝ)) ≤ (q A (2 ^ t) : ℝ) * c t := by
        have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 100 * √((2 ^ t : ℕ) : ℝ))
          (sqrt_pos.2 hlog_pos) (sqrt_le_sqrt hlog)
        have K : 100 * √((2 ^ t : ℕ) : ℝ) / √(2 * (s : ℝ)) ≤ (q A (2 ^ t) : ℝ) := hdiv.trans H.le
        have := mul_le_mul_of_nonneg_right K (by positivity : 0 ≤ c t)
        have hsimpl : 100 * √((2 ^ t : ℕ) : ℝ) / √(2 * (s : ℝ)) * c t = 100 / √(2 * (s : ℝ)) := by
          dsimp [c]; have : 0 < √((2 ^ t : ℕ) : ℝ) := sqrt_pos.2 (by positivity); field_simp
        linarith
      have hcdiff : (1 / 4 : ℝ) * c t ≤ c t - c (t + 1) := by
        rw [hc_step]
        have hs2 : (4 / 3 : ℝ) ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hinv : 1 / √2 ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
        have : c t / √2 ≤ (3 / 4) * c t := by rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right (by simpa using hinv) (by positivity)
        linarith
      calc 25 / √(2 * (s : ℝ)) = (1 / 4) * (100 / √(2 * (s : ℝ))) := by ring
        _ ≤ (1 / 4) * ((q A (2 ^ t) : ℝ) * c t) := mul_le_mul_of_nonneg_left hsc_lo (by norm_num)
        _ = (q A (2 ^ t) : ℝ) * ((1 / 4) * c t) := by ring
        _ ≤ (q A (2 ^ t) : ℝ) * (c t - c (t + 1)) := mul_le_mul_of_nonneg_left hcdiff (cast_nonneg _)
    have hsum_lo : ((s - 2 : ℕ) : ℝ) * (25 / √(2 * (s : ℝ))) ≤
        ∑ t ∈ Ico (s + 2) (2 * s), (q A (2 ^ t) : ℝ) * (c t - c (t + 1)) := by
      calc _ = ∑ _t ∈ Ico (s + 2) (2 * s), (25 / √(2 * (s : ℝ))) := by
            rw [sum_const, card_Ico, show 2 * s - (s + 2) = s - 2 by omega, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum R
    have hs_ge : (s : ℝ) / 2 ≤ ((s - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ s), cast_ofNat]
      have h6 : (6 : ℝ) ≤ s := by exact_mod_cast hs6
      linarith
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hsqs : √s ^ 2 = s := sq_sqrt hs_pos.le
    have hstep1 : 8 * √s ≤ ((s - 2 : ℕ) : ℝ) * (25 / √(2 * (s : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_right hs_ge (by positivity : 0 ≤ 25 / √(2 * (s : ℝ)))
      refine le_trans ?_ hmul
      have H : √(2 * (s : ℝ)) = √2 * √s := sqrt_mul (by norm_num) _
      have K : √2 < 25 / 16 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hden : 0 < 2 * (√2 * √s) := by positivity
      rw [H, _root_.div_mul_div_comm, le_div_iff₀ hden]
      have h3 : 8 * √s * (2 * (√2 * √s)) = 16 * √2 * (√s ^ 2) := by ring
      rw [h3, hsqs]; nlinarith
    have h2le : (2 : ℝ) ≤ √s := by
      rw [le_sqrt (by norm_num) hs_pos.le]; exact_mod_cast (show 4 ≤ s by omega)
    linarith [V, k]
  have hL : 7 * (r : ℝ) * √s ≤ ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j := by
    have := mul_le_mul_of_nonneg_left hlow (cast_nonneg r); linarith
  have hCS := sum_mul_sq_le_sq_mul_sq (Icc r (r ^ 2)) (fun j => ((W j).card : ℝ)) (fun j => 1 / √j)
  have X : ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) * (1 / √j) = ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j :=
    sum_congr rfl fun _ _ => by ring
  have Y : ∑ j ∈ Icc r (r ^ 2), (1 / √j) ^ 2 = ∑ j ∈ Icc r (r ^ 2), (1 / (j : ℝ)) :=
    sum_congr rfl fun j _ => by rw [div_pow, one_pow, sq_sqrt (cast_nonneg j)]
  rw [X, Y] at hCS
  have hsq_b : ∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) ^ 2 ≤ 5 * (r : ℝ) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc hr1 le_rfl) fun _ _ _ => sq_nonneg _).trans
      (by exact_mod_cast ws B hr1)
  have hharm_b : ∑ j ∈ Icc r (r ^ 2), (1 / (j : ℝ)) ≤ 2 * (s : ℝ) := by
    have H := dh s; rw [← hr2_eq] at H
    have : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    linarith
  have hLHS2 : 49 * (r : ℝ) ^ 2 * s ≤ (∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) / √j) ^ 2 := by
    have H := pow_le_pow_left₀ (by positivity) hL 2
    have K : (7 * (r : ℝ) * √s) ^ 2 = 49 * (r : ℝ) ^ 2 * s := by
      rw [mul_pow, mul_pow, sq_sqrt (cast_nonneg s)]; ring
    linarith
  have hRHS2 : (∑ j ∈ Icc r (r ^ 2), ((W j).card : ℝ) ^ 2) * ∑ j ∈ Icc r (r ^ 2), (1 / (j : ℝ)) ≤
      10 * (r : ℝ) ^ 2 * s := by
    have := mul_le_mul hsq_b hharm_b (sum_nonneg fun _ _ => by positivity) (by positivity)
    linarith
  have hpos_rs : 0 < (r : ℝ) ^ 2 * s := by
    have : (0 : ℝ) < r := cast_pos.2 (by omega)
    have : (0 : ℝ) < s := cast_pos.2 (by omega)
    positivity
  linarith
