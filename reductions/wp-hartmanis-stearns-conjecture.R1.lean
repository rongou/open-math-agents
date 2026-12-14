import OMAStatements.S_wp_hartmanis_stearns_conjecture

-- Credit: @PipeCruz

/-!
Reduction of the Hartmanis-Stearns conjecture on real-time computable base-b expansions (b >= 2)
into the single-work-tape real-time Turing machine regime (k = 1, Hennie crossing-sequence regime)
and the multi-work-tape regime (2 <= k) for non-ultimately-periodic digit sequences.

Unconditional results established before splitting:
1. Summability and rationality of ultimately periodic base-b expansions (summable_base_digits and
   exists_rat_of_eventually_periodic): for every b >= 2 and w : N -> Fin b, the fractional series
   sum w(n) / b^(n + 1) converges absolutely, and whenever w is ultimately periodic (w(n + P) = w(n)
   for all n >= N with P > 0), any real x with Int.fract x equal to this series is rational.
2. Complete resolution of zero-work-tape real-time machines (config_zero_ext and
   zero_tapes_eventually_periodic): when k = 0, Config 0 s g is determined solely by its finite
   control state in Fin s, so the configuration and output streams are ultimately Q-periodic,
   forcing the strictly monotone output-time sequence t to satisfy t(n + P) = t(n) + Q eventually
   and making w ultimately periodic (hence x rational).
-/

open OMA.S_wp_hartmanis_stearns_conjecture
open scoped BigOperators

namespace OMA.R_wp_hartmanis_stearns_conjecture_R1

private lemma summable_base_digits {b : ℕ} (hb : 2 ≤ b) (w : ℕ → Fin b) :
    Summable (fun n : ℕ => ((w n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) / (b : ℝ) < 1 := by
    rw [div_lt_one hb_pos]
    exact_mod_cast (by omega : 1 < b)
  have hgeom : Summable (fun n : ℕ => ((1 : ℝ) / (b : ℝ)) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hb1
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hwn : ((w n : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (w n).isLt.le
  rw [one_div_pow]
  calc ((w n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)
      ≤ (b : ℝ) / (b : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right hwn (by positivity)
    _ = 1 / (b : ℝ) ^ n := by
        rw [pow_succ']
        field_simp [hb_pos.ne']

private lemma exists_rat_of_eventually_periodic {b : ℕ} (hb : 2 ≤ b)
    (x : ℝ) (w : ℕ → Fin b)
    (hper : ∃ N P : ℕ, 0 < P ∧ ∀ n : ℕ, N ≤ n → w (n + P) = w n)
    (hfract : Int.fract x = ∑' n : ℕ, ((w n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) :
    ∃ q : ℚ, (q : ℝ) = x := by
  rcases hper with ⟨N, P, hP, hw⟩
  let f : ℕ → ℝ := fun n => ((w n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)
  have hf : Summable f := summable_base_digits hb w
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbP_gt : (1 : ℝ) < (b : ℝ) ^ P := by
    have hnat : 1 < b ^ P := Nat.one_lt_pow hP.ne' (by omega)
    exact_mod_cast hnat
  have hbP_ne : (b : ℝ) ^ P - 1 ≠ 0 := sub_ne_zero.mpr hbP_gt.ne'
  have hsplitN : (∑ i ∈ Finset.range N, f i) + ∑' k : ℕ, f (k + N) = ∑' n : ℕ, f n :=
    hf.sum_add_tsum_nat_add N
  have hsplitNP : (∑ i ∈ Finset.range (N + P), f i) + ∑' k : ℕ, f (k + (N + P)) = ∑' n : ℕ, f n :=
    hf.sum_add_tsum_nat_add (N + P)
  have htail : ∀ k : ℕ, f (k + (N + P)) = ((1 : ℝ) / (b : ℝ) ^ P) * f (k + N) := by
    intro k
    have hwk : w (k + N + P) = w (k + N) := hw (k + N) (Nat.le_add_left N k)
    have hidx : k + (N + P) = k + N + P := by omega
    dsimp only [f]
    rw [hidx, hwk]
    have hexp : k + N + P + 1 = P + (k + N + 1) := by omega
    rw [hexp, pow_add]
    ring
  have htsum_tail : (∑' k : ℕ, f (k + (N + P))) =
      ((1 : ℝ) / (b : ℝ) ^ P) * ∑' k : ℕ, f (k + N) := by
    simp_rw [htail]
    exact tsum_mul_left
  have hlin : ((b : ℝ) ^ P - 1) * (∑' n : ℕ, f n) =
      (b : ℝ) ^ P * (∑ i ∈ Finset.range (N + P), f i) - ∑ i ∈ Finset.range N, f i := by
    have hbp0 : (b : ℝ) ^ P ≠ 0 := pow_ne_zero P hb_pos.ne'
    have h1 := congr_arg ((b : ℝ) ^ P * ·) hsplitNP
    rw [mul_add, htsum_tail, ← mul_assoc, mul_one_div_cancel hbp0, one_mul] at h1
    linarith [hsplitN, h1]
  let q_fract : ℚ :=
    ((b : ℚ) ^ P * (∑ i ∈ Finset.range (N + P), ((w i : ℕ) : ℚ) / (b : ℚ) ^ (i + 1)) -
      ∑ i ∈ Finset.range N, ((w i : ℕ) : ℚ) / (b : ℚ) ^ (i + 1)) /
      ((b : ℚ) ^ P - 1)
  have hq_fract : (q_fract : ℝ) = Int.fract x := by
    rw [hfract]
    change (q_fract : ℝ) = ∑' n : ℕ, f n
    have hcast : (q_fract : ℝ) =
        ((b : ℝ) ^ P * (∑ i ∈ Finset.range (N + P), f i) - ∑ i ∈ Finset.range N, f i) /
          ((b : ℝ) ^ P - 1) := by
      dsimp only [q_fract, f]
      push_cast
      rfl
    rw [hcast, div_eq_iff hbP_ne]
    linarith [hlin]
  refine ⟨(⌊x⌋ : ℚ) + q_fract, ?_⟩
  push_cast
  rw [hq_fract, Int.floor_add_fract]

private lemma config_zero_ext {s g : ℕ} {c₁ c₂ : Config 0 s g}
    (h : c₁.state = c₂.state) : c₁ = c₂ := by
  cases c₁
  cases c₂
  dsimp only at h
  subst h
  congr
  · funext i
    exact Fin.elim0 i
  · funext i
    exact Fin.elim0 i

private lemma zero_tapes_eventually_periodic {s g : ℕ} {α : Type}
    (M : Machine 0 s g α) {w : ℕ → α} {t : ℕ → ℕ}
    (ht_mono : StrictMono t)
    (ht_out : ∀ n : ℕ, M.output (t n) = some (w n))
    (ht_all : ∀ m : ℕ, (M.output m).isSome → m ∈ Set.range t) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n : ℕ, N ≤ n → w (n + P) = w n := by
  obtain ⟨a, b, hab_ne, hab_st⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (M.config n).state)
  have hex_loop : ∃ m₀ Q : ℕ, 0 < Q ∧ M.config (m₀ + Q) = M.config m₀ := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a, b - a, by omega, by
        rw [Nat.add_sub_of_le hlt.le]
        exact config_zero_ext hab_st.symm⟩
    · exact ⟨b, a - b, by omega, by
        rw [Nat.add_sub_of_le hgt.le]
        exact config_zero_ext hab_st⟩
  rcases hex_loop with ⟨m₀, Q, hQ, hcfg0⟩
  have hcfg_per : ∀ m : ℕ, m₀ ≤ m → M.config (m + Q) = M.config m := by
    intro m hm
    have hm_eq : m = (m - m₀) + m₀ := by omega
    have hmQ_eq : m + Q = (m - m₀) + (m₀ + Q) := by omega
    unfold Machine.config at hcfg0 ⊢
    rw [hmQ_eq, Function.iterate_add_apply, hcfg0, ← Function.iterate_add_apply, ← hm_eq]
  have hout_per : ∀ m : ℕ, m₀ ≤ m → M.output (m + Q) = M.output m := by
    intro m hm
    unfold Machine.output
    rw [hcfg_per m hm]
  have htm₀_some : (M.output (t m₀ + Q)).isSome := by
    rw [hout_per (t m₀) (ht_mono.id_le m₀), ht_out m₀]
    rfl
  obtain ⟨r, hr⟩ := ht_all (t m₀ + Q) htm₀_some
  have hm₀_lt_r : m₀ < r := by
    apply ht_mono.lt_iff_lt.mp
    omega
  let P : ℕ := r - m₀
  have hP : 0 < P := by omega
  have ht_shift : ∀ k : ℕ, t (m₀ + k + P) = t (m₀ + k) + Q := by
    intro k
    induction k with
    | zero =>
      have hr_eq : m₀ + 0 + P = r := by omega
      rw [hr_eq, Nat.add_zero]
      exact hr
    | succ k ih =>
      have hle1 : t (m₀ + (k + 1) + P) ≤ t (m₀ + (k + 1)) + Q := by
        have hsome1 : (M.output (t (m₀ + (k + 1)) + Q)).isSome := by
          rw [hout_per (t (m₀ + (k + 1))) (le_trans (Nat.le_add_right m₀ _) (ht_mono.id_le _)),
            ht_out]
          rfl
        obtain ⟨r', hr'⟩ := ht_all (t (m₀ + (k + 1)) + Q) hsome1
        have hlt_t : t (m₀ + k + P) < t r' := by
          have hk_lt : t (m₀ + k) < t (m₀ + (k + 1)) := ht_mono (by omega)
          omega
        have hkP_lt : m₀ + k + P < r' := ht_mono.lt_iff_lt.mp hlt_t
        have hle_idx : m₀ + (k + 1) + P ≤ r' := by omega
        calc t (m₀ + (k + 1) + P) ≤ t r' := ht_mono.monotone hle_idx
          _ = t (m₀ + (k + 1)) + Q := hr'
      have hle2 : t (m₀ + (k + 1)) + Q ≤ t (m₀ + (k + 1) + P) := by
        have hgt_t : t (m₀ + k) + Q < t (m₀ + (k + 1) + P) := by
          rw [← ih]
          exact ht_mono (by omega)
        have hge_m₀ : m₀ ≤ t (m₀ + (k + 1) + P) - Q := by
          have hm₀k : m₀ ≤ t (m₀ + k) := le_trans (Nat.le_add_right m₀ k) (ht_mono.id_le _)
          omega
        have hsome2 : (M.output (t (m₀ + (k + 1) + P) - Q)).isSome := by
          have hsub_add : t (m₀ + (k + 1) + P) - Q + Q = t (m₀ + (k + 1) + P) := by omega
          rw [← hout_per _ hge_m₀, hsub_add, ht_out]
          rfl
        obtain ⟨u, hu⟩ := ht_all (t (m₀ + (k + 1) + P) - Q) hsome2
        have htu_gt : t (m₀ + k) < t u := by omega
        have hu_gt : m₀ + k < u := ht_mono.lt_iff_lt.mp htu_gt
        have hle_u : t (m₀ + (k + 1)) ≤ t u := ht_mono.monotone (by omega)
        omega
      exact le_antisymm hle1 hle2
  refine ⟨m₀, P, hP, fun n hn => ?_⟩
  have ht_eq : t (n + P) = t n + Q := by
    have h1 := ht_shift (n - m₀)
    have h2 : m₀ + (n - m₀) + P = n + P := by omega
    have h3 : m₀ + (n - m₀) = n := by omega
    rwa [h2, h3] at h1
  have hsome_eq : some (w (n + P)) = some (w n) := by
    rw [← ht_out (n + P), ht_eq, hout_per (t n) (le_trans hn (ht_mono.id_le n)), ht_out n]
  exact Option.some.inj hsome_eq

def H1 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (w : ℕ → Fin b),
    (¬ ∃ N P : ℕ, 0 < P ∧ ∀ n : ℕ, N ≤ n → w (n + P) = w n) →
    (∃ (s g : ℕ) (M : Machine 1 s g (Fin b)) (C : ℕ) (t : ℕ → ℕ),
      StrictMono t ∧ t 0 ≤ C ∧ (∀ n, t (n + 1) ≤ t n + C) ∧
      (∀ n, M.output (t n) = some (w n)) ∧
      (∀ m, (M.output m).isSome → m ∈ Set.range t)) →
    Int.fract x = ∑' n : ℕ, ((w n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) →
    (∃ q : ℚ, (q : ℝ) = x) ∨ Transcendental ℚ x

def H2 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (x : ℝ) (w : ℕ → Fin b),
    (¬ ∃ N P : ℕ, 0 < P ∧ ∀ n : ℕ, N ≤ n → w (n + P) = w n) →
    ∀ (k : ℕ), 2 ≤ k →
    (∃ (s g : ℕ) (M : Machine k s g (Fin b)) (C : ℕ) (t : ℕ → ℕ),
      StrictMono t ∧ t 0 ≤ C ∧ (∀ n, t (n + 1) ≤ t n + C) ∧
      (∀ n, M.output (t n) = some (w n)) ∧
      (∀ m, (M.output m).isSome → m ∈ Set.range t)) →
    Int.fract x = ∑' n : ℕ, ((w n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) →
    (∃ q : ℚ, (q : ℝ) = x) ∨ Transcendental ℚ x

theorem main : H1 → H2 → type_of% @OMA.S_wp_hartmanis_stearns_conjecture.main := by
  intro h1 h2 b hb x w hrtc hfract
  by_cases hper : ∃ N P : ℕ, 0 < P ∧ ∀ n : ℕ, N ≤ n → w (n + P) = w n
  · exact Or.inl (exists_rat_of_eventually_periodic hb x w hper hfract)
  · rcases hrtc with ⟨k, s, g, M, C, t, ht_mono, ht0, htsucc, htout, htall⟩
    by_cases hk0 : k = 0
    · subst hk0
      exact Or.inl (exists_rat_of_eventually_periodic hb x w
        (zero_tapes_eventually_periodic M ht_mono htout htall) hfract)
    · by_cases hk1 : k = 1
      · subst hk1
        exact h1 b hb x w hper ⟨s, g, M, C, t, ht_mono, ht0, htsucc, htout, htall⟩ hfract
      · have hk2 : 2 ≤ k := by omega
        exact h2 b hb x w hper k hk2 ⟨s, g, M, C, t, ht_mono, ht0, htsucc, htout, htall⟩ hfract

end OMA.R_wp_hartmanis_stearns_conjecture_R1
