import OMAStatements.S_erdos_635
open Finset Nat

open Filter

namespace E635

theorem pair_bound (t N p : ℕ) (hp0 : 0 < p) (htp : t ≤ p) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hprop : ∀ a ∈ A, ∀ b ∈ A, a + t ≤ b → ¬ (b - a) ∣ b) :
    2 * (A.filter (fun a => p ∣ a)).card ≤ N / p + 1 := by
  classical
  have hdisj : Disjoint (A.filter (fun a => p ∣ a)) ((A.filter (fun a => p ∣ a)).image (· + p)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
    rw [mem_filter] at hx hy
    apply hprop y hy.1 (y + p) hx.1 (by omega)
    rw [Nat.add_sub_cancel_left]
    exact dvd_add hy.2 dvd_rfl
  have hsub : (A.filter (fun a => p ∣ a)) ∪ (A.filter (fun a => p ∣ a)).image (· + p)
      ⊆ (Finset.Ioc 0 (N + p)).filter (fun x => p ∣ x) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · rw [mem_filter] at hx ⊢
      have := hA hx.1
      rw [mem_Icc] at this
      rw [mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, hx.2⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      rw [mem_filter] at hy ⊢
      have := hA hy.1
      rw [mem_Icc] at this
      rw [mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, dvd_add hy.2 dvd_rfl⟩
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective p),
    Nat.Ioc_filter_dvd_card_eq_div, add_div_right _ hp0] at h1
  omega

theorem div_lower (N p : ℕ) (hp : 0 < p) : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := lt_div_mul_add (a := N) hp
  have h' : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem count_dvd (N d : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, if d ∣ n then (1 : ℝ) else 0) = ((N / d : ℕ) : ℝ) := by
  rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div]

theorem sum_g_le (t N : ℕ) (I : Finset ℕ) (hI : ∀ p ∈ I, 0 < p ∧ t ≤ p) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hprop : ∀ a ∈ A, ∀ b ∈ A, a + t ≤ b → ¬ (b - a) ∣ b) :
    2 * ∑ a ∈ A, (∑ p ∈ I, if p ∣ a then (1 : ℝ) else 0)
      ≤ N * (∑ p ∈ I, 1 / (p : ℝ)) + I.card := by
  rw [sum_comm, mul_sum, mul_sum, card_eq_sum_ones, cast_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [sum_boole]
  have h := pair_bound t N p (hI p hp).1 (hI p hp).2 A hA hprop
  have h' : (2 * (A.filter (fun a => p ∣ a)).card : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 := by
    exact_mod_cast h
  have h'' := cast_div_le (α := ℝ) (m := N) (n := p)
  rw [cast_one, mul_one_div]
  linarith

theorem sum_g_ge (N : ℕ) (I : Finset ℕ) (hI : ∀ p ∈ I, 0 < p) :
    (N : ℝ) * (∑ p ∈ I, 1 / (p : ℝ)) - I.card
      ≤ ∑ n ∈ Finset.Ioc 0 N, (∑ p ∈ I, if p ∣ n then (1 : ℝ) else 0) := by
  rw [sum_comm, mul_sum, card_eq_sum_ones, cast_sum,
    ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  rw [count_dvd]
  have := div_lower N p (hI p hp)
  rw [cast_one, mul_one_div]
  linarith

theorem lcm_term (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ((N / Nat.lcm p q : ℕ) : ℝ)
      ≤ N * (1 / (p : ℝ) * (1 / (q : ℝ))) + if p = q then N * (1 / (q : ℝ)) else 0 := by
  split_ifs with h
  · subst h
    rw [lcm_self]
    have h1 := cast_div_le (α := ℝ) (m := N) (n := p)
    have h2 : 0 ≤ (N : ℝ) * (1 / (p : ℝ) * (1 / (p : ℝ))) := by positivity
    have h3 : (N : ℝ) * (1 / (p : ℝ)) = N / p := mul_one_div _ _
    linarith
  · rw [((coprime_primes hp hq).mpr h).lcm_eq_mul, add_zero]
    have h1 := cast_div_le (α := ℝ) (m := N) (n := p * q)
    calc _ ≤ _ := h1
      _ = _ := by rw [cast_mul]; ring

theorem sum_sq_sub (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    ∑ n ∈ s, (f n - c) ^ 2 = ∑ n ∈ s, f n ^ 2 - 2 * c * ∑ n ∈ s, f n + s.card * c ^ 2 := by
  have : ∀ n ∈ s, (f n - c) ^ 2 = f n ^ 2 - 2 * c * f n + c ^ 2 := fun n _ => by ring
  rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, nsmul_eq_mul]

theorem sum_g_sq_le (N : ℕ) (I : Finset ℕ) (hI : ∀ p ∈ I, p.Prime) :
    ∑ n ∈ Finset.Ioc 0 N, (∑ p ∈ I, if p ∣ n then (1 : ℝ) else 0) ^ 2
      ≤ N * ((∑ p ∈ I, 1 / (p : ℝ)) ^ 2 + ∑ p ∈ I, 1 / (p : ℝ)) := by
  classical
  have key : ∀ n ∈ Finset.Ioc 0 N, (∑ p ∈ I, if p ∣ n then (1 : ℝ) else 0) ^ 2
      = ∑ p ∈ I, ∑ q ∈ I, if Nat.lcm p q ∣ n then (1 : ℝ) else 0 := by
    intro n _
    rw [sq, sum_mul_sum]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n <;> simp [hpn, hqn, Nat.lcm_dvd_iff]
  rw [sum_congr rfl key, sum_comm]
  rw [sum_congr rfl (fun p _ => sum_comm)]
  calc _ ≤ ∑ p ∈ I, ∑ q ∈ I, ((N : ℝ) * (1 / (p : ℝ) * (1 / (q : ℝ)))
          + if p = q then (N : ℝ) * (1 / (q : ℝ)) else 0) := by
        apply sum_le_sum
        intro p hp
        apply sum_le_sum
        intro q hq
        rw [count_dvd]
        exact lcm_term N p q (hI p hp) (hI q hq)
    _ = _ := by
        rw [mul_add, sq, sum_mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro p hp
        rw [sum_add_distrib, mul_sum, sum_ite_eq, if_pos hp]

theorem var_le (N : ℕ) (I : Finset ℕ) (hI : ∀ p ∈ I, p.Prime) :
    ∑ n ∈ Finset.Ioc 0 N, ((∑ p ∈ I, if p ∣ n then (1 : ℝ) else 0) - ∑ p ∈ I, 1 / (p : ℝ)) ^ 2
      ≤ N * (∑ p ∈ I, 1 / (p : ℝ)) + 2 * (∑ p ∈ I, 1 / (p : ℝ)) * I.card := by
  have h1 := sum_g_sq_le N I hI
  have h2 := sum_g_ge N I (fun p hp => (hI p hp).pos)
  have hl : 0 ≤ ∑ p ∈ I, 1 / (p : ℝ) := sum_nonneg (fun p _ => by positivity)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * ∑ p ∈ I, 1 / (p : ℝ))
  rw [sum_sq_sub (Finset.Ioc 0 N) (fun n => ∑ p ∈ I, if p ∣ n then (1 : ℝ) else 0),
    Nat.card_Ioc, Nat.sub_zero]
  nlinarith

theorem exists_primes (t : ℕ) (L : ℝ) :
    ∃ I : Finset ℕ, (∀ p ∈ I, p.Prime ∧ t ≤ p) ∧ L ≤ ∑ p ∈ I, 1 / (p : ℝ) := by
  classical
  have hf0 : ∀ n : ℕ, 0 ≤ (if n.Prime ∧ t ≤ n then 1 / (n : ℝ) else 0) := fun n => by
    split_ifs <;> positivity
  have hns : ¬ Summable (fun n : ℕ => if n.Prime ∧ t ≤ n then 1 / (n : ℝ) else 0) := by
    intro hs
    apply not_summable_one_div_on_primes
    have hh : Summable (fun n : ℕ => if n < t then (1 : ℝ) else 0) := by
      apply summable_of_ne_finset_zero (s := range t)
      intro b hb
      rw [mem_range] at hb
      rw [if_neg hb]
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hs.add hh)
    · exact Set.indicator_nonneg (fun _ _ => by positivity) n
    · by_cases hp : n.Prime
      · rw [Set.indicator_of_mem (show n ∈ {p | Nat.Prime p} from hp)]
        by_cases htn : t ≤ n
        · rw [if_pos ⟨hp, htn⟩, if_neg (by omega)]
          simp
        · have h1 : (1 : ℝ) / n ≤ 1 := by
            rw [div_le_one (by exact_mod_cast hp.pos)]
            exact_mod_cast hp.one_lt.le
          rw [if_neg (fun h => htn h.2), if_pos (by omega)]
          simpa using h1
      · rw [Set.indicator_of_notMem (show n ∉ {p | Nat.Prime p} from hp)]
        exact add_nonneg (hf0 n) (by split_ifs <;> norm_num)
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf0).mp hns
  obtain ⟨n, hn⟩ := (ht.eventually_ge_atTop L).exists
  refine ⟨(range n).filter (fun p => p.Prime ∧ t ≤ p),
    fun p hp => (mem_filter.mp hp).2, ?_⟩
  rw [sum_filter]
  exact hn

theorem final_arith (X N lam m G Q ε : ℝ) (hε : 0 < ε) (hlam : 2 / ε ^ 2 ≤ lam)
    (hN0 : 0 ≤ N) (hX : X ≤ N) (hG : 2 * G ≤ N * lam + m)
    (hsum : 2 * ε * lam * (X * lam - G) ≤ Q + ε ^ 2 * lam ^ 2 * X)
    (hQ : Q ≤ N * lam + 2 * lam * m)
    (hN : ε * lam * m + 2 * lam * m ≤ ε ^ 2 * lam ^ 2 * N / 2) :
    X ≤ (1 / 2 + ε) * N := by
  have hl : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have h2 : 2 ≤ ε ^ 2 * lam := by
    rw [div_le_iff₀ (by positivity)] at hlam
    linarith
  have e1 : ε * lam * (2 * G) ≤ ε * lam * (N * lam + m) :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  have e2 : ε ^ 2 * lam ^ 2 * X ≤ ε ^ 2 * lam ^ 2 * N :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have e3 : 2 * (lam * N) ≤ ε ^ 2 * lam * (lam * N) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have key : X * (2 * ε * lam ^ 2) ≤ ((1 / 2 + ε) * N) * (2 * ε * lam ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_right key (by positivity)

end E635

theorem OMA.solution : type_of% @OMA.S_erdos_635.main := by
  intro t ht ε hε
  obtain ⟨I, hI, hlam⟩ := E635.exists_primes t (2 / ε ^ 2)
  have hlpos : 0 < ∑ p ∈ I, 1 / (p : ℝ) := lt_of_lt_of_le (by positivity) hlam
  have hev : ∀ᶠ N : ℕ in atTop,
      ε * (∑ p ∈ I, 1 / (p : ℝ)) * (I.card : ℝ) + 2 * (∑ p ∈ I, 1 / (p : ℝ)) * (I.card : ℝ)
        ≤ ε ^ 2 * (∑ p ∈ I, 1 / (p : ℝ)) ^ 2 * (N : ℝ) / 2 := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      ((ε * (∑ p ∈ I, 1 / (p : ℝ)) * (I.card : ℝ) + 2 * (∑ p ∈ I, 1 / (p : ℝ)) * (I.card : ℝ))
        * 2 / (ε ^ 2 * (∑ p ∈ I, 1 / (p : ℝ)) ^ 2))] with N hN
    rw [div_le_iff₀ (by positivity)] at hN
    linarith
  filter_upwards [hev] with N hN A hA hprop
  have hAI : A ⊆ Finset.Ioc 0 N := fun x hx => by
    have := hA hx
    simp only [mem_Icc, mem_Ioc] at this ⊢
    omega
  have hX : (A.card : ℝ) ≤ N := by
    have := card_le_card hAI
    rw [card_Ioc] at this
    exact_mod_cast (by omega : A.card ≤ N)
  have hG := E635.sum_g_le t N I (fun p hp => ⟨(hI p hp).1.pos, (hI p hp).2⟩) A hA hprop
  have hQ := E635.var_le N I (fun p hp => (hI p hp).1)
  have hQA : ∑ a ∈ A, ((∑ p ∈ I, if p ∣ a then (1 : ℝ) else 0) - ∑ p ∈ I, 1 / (p : ℝ)) ^ 2
      ≤ ∑ n ∈ Finset.Ioc 0 N,
          ((∑ p ∈ I, if p ∣ n then (1 : ℝ) else 0) - ∑ p ∈ I, 1 / (p : ℝ)) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hAI (fun _ _ _ => sq_nonneg _)
  have hpt : ∀ a ∈ A, 2 * ε * (∑ p ∈ I, 1 / (p : ℝ))
      * ((∑ p ∈ I, 1 / (p : ℝ)) - (∑ p ∈ I, if p ∣ a then (1 : ℝ) else 0))
      ≤ ((∑ p ∈ I, if p ∣ a then (1 : ℝ) else 0) - ∑ p ∈ I, 1 / (p : ℝ)) ^ 2
        + ε ^ 2 * (∑ p ∈ I, 1 / (p : ℝ)) ^ 2 := fun a _ => by
    nlinarith [sq_nonneg ((∑ p ∈ I, if p ∣ a then (1 : ℝ) else 0) - ∑ p ∈ I, 1 / (p : ℝ)
      + ε * ∑ p ∈ I, 1 / (p : ℝ))]
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  exact E635.final_arith (A.card : ℝ) N (∑ p ∈ I, 1 / (p : ℝ)) (I.card : ℝ) _ _ ε hε hlam
    (cast_nonneg N) hX hG (by linarith) hQ hN
