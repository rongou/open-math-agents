import OMAReductions.R_oeis_a274264_R1
import Mathlib

-- Step oeis-a274264.R1.H1 (reduction by @kaitsbox37-pixel): squarefree numbers congruent to 5 mod 8 have
-- density 1/pi^2. This is the merged parent proof proofs/oeis-a274264.lean by @asieke (PR #140256),
-- adapted from the classes {5, 6, 7} to the single class 5: only odd d contribute to the Moebius
-- expansion, d^2 = 1 mod 8 preserves the class, and (1/8) * sum over odd d of mu(d)/d^2 = (1/8)(8/pi^2).

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

namespace A274264H1

lemma sq_dvd_iff {a b d : ℕ} (ha : Squarefree a) (hb : 0 < b) : d ^ 2 ∣ b ^ 2 * a ↔ d ∣ b := by
  constructor
  · intro h
    have hg : 0 < Nat.gcd d b := Nat.gcd_pos_of_pos_right _ hb
    obtain ⟨d', b', hc, hd, hb'⟩ := Nat.exists_coprime d b
    set g := Nat.gcd d b
    have h2 : (d' ^ 2) * g ^ 2 ∣ (b' ^ 2 * a) * g ^ 2 := by
      have : d ^ 2 ∣ b ^ 2 * a := h
      rw [hd, hb'] at this
      have e1 : (d' * g) ^ 2 = d' ^ 2 * g ^ 2 := by ring
      have e2 : (b' * g) ^ 2 * a = (b' ^ 2 * a) * g ^ 2 := by ring
      rwa [e1, e2] at this
    have h3 : d' ^ 2 ∣ b' ^ 2 * a := Nat.dvd_of_mul_dvd_mul_right (by positivity) h2
    have h4 : d' ^ 2 ∣ a := (Nat.Coprime.pow 2 2 hc).dvd_of_dvd_mul_left h3
    have h5 : IsUnit d' := ha d' (by simpa [sq] using h4)
    rw [Nat.isUnit_iff] at h5
    rw [hd, hb', h5, one_mul]
    exact Dvd.intro_left b' rfl
  · intro h
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h 2) a

lemma sum_moeb_div (b : ℕ) : (∑ d ∈ b.divisors, (μ d : ℤ)) = if b = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ => f b) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply] at this
  rw [this]; simp [ArithmeticFunction.one_apply]

lemma sqf_ind {k K : ℕ} (hk : 0 < k) (hK : k < K) :
    (if Squarefree k then (1 : ℤ) else 0) =
      ∑ d ∈ range K, if d ^ 2 ∣ k then (μ d : ℤ) else 0 := by
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree k
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hab; omega
    · exact h
  subst hab
  have : ∀ d ∈ range K, (if d ^ 2 ∣ b ^ 2 * a then (μ d : ℤ) else 0) =
      if d ∈ b.divisors then (μ d : ℤ) else 0 := by
    intro d _
    simp only [sq_dvd_iff ha hb, Nat.mem_divisors]
    simp [hb.ne']
  rw [sum_congr rfl this, ← sum_filter]
  have hsub : (range K).filter (fun d => d ∈ b.divisors) = b.divisors := by
    ext d
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    intro hd
    have := Nat.divisor_le hd
    have : b ≤ b ^ 2 * a := by
      have ha0 : 0 < a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h; simp at hk
        · exact h
      calc b ≤ b ^ 2 := by nlinarith
        _ ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ ha0
    omega
  rw [hsub, sum_moeb_div]
  by_cases h1 : b = 1
  · subst h1; simp [ha]
  · rw [if_neg h1, if_neg]
    intro hs
    have : IsUnit b := hs b (by rw [← sq]; exact Dvd.intro a rfl)
    exact h1 (Nat.isUnit_iff.mp this)

def P (k : ℕ) : Prop := k % 8 = 5

instance : DecidablePred P := fun k => by unfold P; infer_instance

def c (M : ℕ) : ℕ := ((Icc 1 M).filter P).card

lemma c_formula (M : ℕ) : c M = (M + 3) / 8 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have : (Icc 1 (M + 1)).filter P = insert (M + 1) ((Icc 1 M).filter P) ∨
        (Icc 1 (M + 1)).filter P = (Icc 1 M).filter P := by
      by_cases hp : P (M + 1)
      · left; ext x; simp only [mem_filter, mem_Icc, mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases Nat.lt_or_ge x (M + 1) with h | h
          · right; exact ⟨⟨h1, by omega⟩, h3⟩
          · left; omega
        · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
          · subst h; exact ⟨⟨by omega, le_rfl⟩, hp⟩
          · exact ⟨⟨h1, by omega⟩, h3⟩
      · right; ext x; simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases Nat.lt_or_ge x (M + 1) with h | h
          · exact ⟨⟨h1, by omega⟩, h3⟩
          · exact absurd (show x = M + 1 by omega ▸ h3) hp
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    unfold c at ih ⊢
    by_cases hp : P (M + 1)
    · rcases this with h | h
      · rw [h, card_insert_of_notMem (by simp), ih]
        unfold P at hp; omega
      · exfalso
        have : M + 1 ∈ (Icc 1 (M + 1)).filter P := by simp [hp]
        rw [h] at this; simp at this
    · rcases this with h | h
      · exfalso
        have : M + 1 ∈ (Icc 1 (M + 1)).filter P := by rw [h]; simp
        exact hp (mem_filter.mp this).2
      · rw [h, ih]; unfold P at hp; omega


lemma odd_sq_mod {d : ℕ} (hd : Odd d) : d ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  obtain ⟨j, rfl⟩ := hd
  have : (2 * j + 1) % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  interval_cases h : (2 * j + 1) % 8 <;> omega

lemma cnt (N d : ℕ) :
    ((Icc 1 N).filter (fun k => P k ∧ d ^ 2 ∣ k)).card = if Odd d then c (N / d ^ 2) else 0 := by
  split_ifs with hd
  · have hD := odd_sq_mod hd
    have hDpos : 0 < d ^ 2 := by
      have : d ≠ 0 := by rintro rfl; simp at hd
      positivity
    unfold c
    symm
    apply Finset.card_nbij' (fun m => d ^ 2 * m) (fun k => k / d ^ 2)
    · intro m hm
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hm ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hDpos).mp h2
      · unfold P at h3 ⊢; rw [Nat.mul_mod, hD, one_mul, Nat.mod_mod]; exact h3
      · exact Dvd.intro m rfl
    · intro k hk
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hk ⊢
      obtain ⟨⟨h1, h2⟩, h3, ⟨m, rfl⟩⟩ := hk
      rw [Nat.mul_div_cancel_left _ hDpos]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · rw [Nat.le_div_iff_mul_le hDpos, mul_comm]; exact h2
      · unfold P at h3 ⊢; rw [Nat.mul_mod, hD, one_mul, Nat.mod_mod] at h3; exact h3
    · intro m _
      simp only
      exact Nat.mul_div_cancel_left _ hDpos
    · intro k hk
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hk
      exact Nat.mul_div_cancel' hk.2.2
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro k hk ⟨hP, hdk⟩
    rw [Nat.not_odd_iff_even] at hd
    obtain ⟨j, rfl⟩ := hd
    have : 4 ∣ k := by
      have : 4 ∣ (j + j) ^ 2 := ⟨j ^ 2, by ring⟩
      exact this.trans hdk
    unfold P at hP; omega

lemma count_eq (N : ℕ) :
    (((Icc 1 N).filter (fun k => Squarefree k ∧ P k)).card : ℤ) =
      ∑ d ∈ range (N + 1), if Odd d then (μ d : ℤ) * (c (N / d ^ 2) : ℤ) else 0 := by
  rw [card_filter, Nat.cast_sum]
  have h1 : ∀ k ∈ Icc 1 N, (((if Squarefree k ∧ P k then 1 else 0 : ℕ)) : ℤ) =
      ∑ d ∈ range (N + 1), if P k ∧ d ^ 2 ∣ k then (μ d : ℤ) else 0 := by
    intro k hk
    rw [mem_Icc] at hk
    by_cases hp : P k
    · have := sqf_ind (K := N + 1) (by omega : 0 < k) (by omega)
      simp only [hp, and_true, true_and]
      rw [← this]; split_ifs <;> simp
    · simp [hp]
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, cnt, nsmul_eq_mul]
  split_ifs <;> simp [mul_comm]


lemma c_le (M : ℕ) : c M ≤ M := by rw [c_formula]; omega

lemma est {D N : ℕ} (hD : 0 < D) (hN : 0 < N) :
    |((c (N / D) : ℕ) : ℝ) / N - 1 / (8 * D)| ≤ 3 / N := by
  have hf := c_formula (N / D)
  have h1 : 8 * c (N / D) ≤ (N / D) + 3 := by omega
  have h2 : (N / D) ≤ 8 * c (N / D) + 7 := by omega
  have h3 : N / D * D ≤ N := Nat.div_mul_le_self N D
  have h4 : N < N / D * D + D := Nat.lt_div_mul_add hD
  set M := N / D
  set C := c M
  have r1 : (8 * C : ℝ) ≤ M + 3 := by exact_mod_cast h1
  have r2 : (M : ℝ) ≤ 8 * C + 7 := by exact_mod_cast h2
  have r3 : (M * D : ℝ) ≤ N := by exact_mod_cast h3
  have r4 : (N : ℝ) < M * D + D := by exact_mod_cast h4
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : (C : ℝ) / N - 1 / (8 * D) = (8 * D * C - N) / (8 * D * N) := by
    field_simp
  rw [key, abs_div, abs_of_pos (show (0:ℝ) < 8 * D * N by positivity), div_le_iff₀ (by positivity), abs_le]
  have q1 : (D : ℝ) * (8 * C) ≤ D * (M + 3) := mul_le_mul_of_nonneg_left r1 hDr.le
  have q2 : (D : ℝ) * M ≤ D * (8 * C + 7) := mul_le_mul_of_nonneg_left r2 hDr.le
  have e : 3 / (N : ℝ) * (8 * D * N) = 24 * D := by field_simp; ring
  rw [e]
  constructor <;> nlinarith

noncomputable def mf (d : ℕ) : ℝ := (μ d : ℝ) / (d : ℝ) ^ 2

lemma mf_bound (d : ℕ) : ‖mf d‖ ≤ 1 / (d : ℝ) ^ 2 := by
  simp only [mf, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := abs_moebius_le_one (n := d)
  exact_mod_cast this

lemma mf_summable : Summable mf :=
  Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by norm_num)) mf_bound

lemma mf_hasSum : HasSum mf (6 / Real.pi ^ 2) := by
  have hL := LSeries_one_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [LSeries_one_eq_riemannZeta (by norm_num), riemannZeta_two] at hL
  have hLs : LSeries (fun n => ((μ n : ℤ) : ℂ)) 2 = ((∑' d, mf d : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1; ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [mf]
    · rw [LSeries.term_of_ne_zero hn]; simp [mf]
  rw [hLs] at hL
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : ((∑' d, mf d : ℝ) : ℂ) = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    generalize (∑' d, mf d) = S at hL ⊢
    push_cast
    field_simp
    linear_combination 6 * hL
  have := Complex.ofReal_injective this
  rw [← this]; exact mf_summable.hasSum

lemma mf_four (j : ℕ) : mf (2 * (2 * j)) = 0 := by
  have : μ (2 * (2 * j)) = 0 := by
    apply moebius_eq_zero_of_not_squarefree
    intro h
    have := Nat.isUnit_iff.mp (h 2 ⟨j, by ring⟩)
    omega
  simp [mf, this]

lemma mf_two_odd (j : ℕ) : mf (2 * (2 * j + 1)) = -(1 / 4) * mf (2 * j + 1) := by
  have hc : Nat.Coprime 2 (2 * j + 1) := by
    rw [Nat.coprime_two_left]; exact odd_two_mul_add_one j
  have : μ (2 * (2 * j + 1)) = - μ (2 * j + 1) := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime Nat.prime_two]
    ring
  unfold mf
  rw [this]
  have : (0 : ℝ) < 2 * j + 1 := by positivity
  push_cast
  field_simp
  ring

lemma moeb_odd_hasSum : HasSum (fun k : ℕ => mf (2 * k + 1)) (8 / Real.pi ^ 2) := by
  have hO : Summable (fun k => mf (2 * k + 1)) :=
    mf_summable.comp_injective (fun a b h => by have h' : 2 * a + 1 = 2 * b + 1 := h; omega)
  obtain ⟨O, hOs⟩ := hO
  have h0 : HasSum (fun j => mf (2 * (2 * j))) 0 := by
    rw [show (fun j => mf (2 * (2 * j))) = fun _ => 0 from funext mf_four]; exact hasSum_zero
  have h1 : HasSum (fun j => mf (2 * (2 * j + 1))) (-(1 / 4) * O) := by
    rw [show (fun j => mf (2 * (2 * j + 1))) = fun j => -(1 / 4) * mf (2 * j + 1) from funext mf_two_odd]
    exact hOs.mul_left _
  have hE := HasSum.even_add_odd (f := fun k => mf (2 * k)) h0 h1
  have htot := HasSum.even_add_odd (f := mf) hE hOs
  have hu := htot.unique mf_hasSum
  have hval : O = 8 / Real.pi ^ 2 := by
    have : O = 4 / 3 * (6 / Real.pi ^ 2) := by linear_combination (4 / 3 : ℝ) * hu
    rw [this]; ring
  rw [← hval]
  exact hOs


noncomputable def F (N d : ℕ) : ℝ :=
  if Odd d then (μ d : ℝ) * ((c (N / d ^ 2) : ℕ) : ℝ) / N else 0

noncomputable def G (d : ℕ) : ℝ := if Odd d then 1 / 8 * mf d else 0

lemma G_hasSum : HasSum G (1 / Real.pi ^ 2) := by
  have h0 : HasSum (fun k => G (2 * k)) 0 := by
    rw [show (fun k => G (2 * k)) = fun _ => 0 from funext fun k => by simp [G]]
    exact hasSum_zero
  have h1 : HasSum (fun k => G (2 * k + 1)) (1 / 8 * (8 / Real.pi ^ 2)) := by
    rw [show (fun k => G (2 * k + 1)) = fun k => 1 / 8 * mf (2 * k + 1) from
      funext fun k => by simp [G]]
    exact moeb_odd_hasSum.mul_left _
  have := HasSum.even_add_odd (f := G) h0 h1
  convert this using 1
  field_simp
  ring

lemma F_tsum {N : ℕ} :
    ∑' d, F N d = (((Icc 1 N).filter (fun k => Squarefree k ∧ P k)).card : ℝ) / N := by
  rw [tsum_eq_sum (s := range (N + 1))]
  · have := congrArg (Int.cast : ℤ → ℝ) (count_eq N)
    push_cast at this
    rw [this, sum_div]
    apply sum_congr rfl
    intro d _
    unfold F
    split_ifs <;> simp
  · intro d hd
    rw [mem_range, not_lt] at hd
    have : N / d ^ 2 = 0 := by
      apply Nat.div_eq_of_lt
      nlinarith
    simp [F, this, c]

lemma F_lim : Filter.Tendsto (fun N : ℕ => ∑' d, F N d) Filter.atTop (nhds (1 / Real.pi ^ 2)) := by
  rw [← G_hasSum.tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 1 / (d : ℝ) ^ 2)
  · exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  · intro d
    by_cases hd : Odd d
    · have hD : 0 < d ^ 2 := by
        have : d ≠ 0 := by rintro rfl; simp at hd
        positivity
      have hlim : Filter.Tendsto (fun N : ℕ => ((c (N / d ^ 2) : ℕ) : ℝ) / N) Filter.atTop
          (nhds (1 / (8 * ((d ^ 2 : ℕ) : ℝ)))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        apply squeeze_zero' (Filter.Eventually.of_forall fun N => norm_nonneg _)
        · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
          exact est hD hN
        · exact tendsto_const_div_atTop_nhds_zero_nat 3
      have := hlim.const_mul (μ d : ℝ)
      simp only [F, G, hd, if_true, mul_div_assoc]
      convert this using 2
      unfold mf
      push_cast
      field_simp
    · simp only [F, G, hd, if_false]
      exact tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN d
    unfold F
    split_ifs with hd
    · have hD : 0 < d ^ 2 := by
        have : d ≠ 0 := by rintro rfl; simp at hd
        positivity
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hDr : (0 : ℝ) < ((d ^ 2 : ℕ) : ℝ) := by exact_mod_cast hD
      have h1 : ((c (N / d ^ 2) : ℕ) : ℝ) ≤ ((N / d ^ 2 : ℕ) : ℝ) := by exact_mod_cast c_le _
      have h2 : ((N / d ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((d ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
      rw [Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, abs_of_pos hNr]
      rw [div_le_iff₀ hNr]
      have hc0 : (0 : ℝ) ≤ ((c (N / d ^ 2) : ℕ) : ℝ) := Nat.cast_nonneg _
      calc |(μ d : ℝ)| * ((c (N / d ^ 2) : ℕ) : ℝ) ≤ 1 * ((N : ℝ) / ((d ^ 2 : ℕ) : ℝ)) := by
            apply mul_le_mul hmu (h1.trans h2) hc0 zero_le_one
        _ = 1 / (d : ℝ) ^ 2 * N := by push_cast; field_simp
    · simp

end A274264H1

theorem OMA.solution : OMA.R_oeis_a274264_R1.H1 := by
  have h : ∀ N : ℕ, (((Finset.Icc 1 N).filter (fun k => Squarefree k ∧ k % 8 = 5)).card : ℝ) / (N : ℝ) =
      ∑' d, A274264H1.F N d := by
    intro N
    rw [A274264H1.F_tsum]
    rfl
  unfold OMA.R_oeis_a274264_R1.H1
  simp_rw [h]
  exact A274264H1.F_lim
