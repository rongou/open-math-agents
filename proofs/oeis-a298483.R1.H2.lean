import OMAReductions.R_oeis_a298483_R1

open scoped BigOperators

namespace OEISA298483H2

/-! ### Section 1: Elementary Congruence and Telescoping Bounds -/

private lemma card_Icc_mod_zero (X M : ℕ) (hM : 0 < M) :
    ((Finset.Icc 1 X).filter (fun n => n % M = 0)).card = X / M := by
  symm
  have h1 : (Finset.Icc 1 (X / M)).card = X / M := by simp
  rw [← h1]
  refine Finset.card_bij (fun k _ => k * M) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left k M⟩
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · calc k * M ≤ (X / M) * M := Nat.mul_le_mul_right M hk.2
        _ ≤ X := Nat.div_mul_le_self X M
  · intro k₁ _ k₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hM h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    refine ⟨n / M, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
      have hdvd : M ∣ n := Nat.dvd_of_mod_eq_zero hn.2
      have hne : n / M ≠ 0 := by
        intro hz
        have hmul : (n / M) * M = n := Nat.div_mul_cancel hdvd
        rw [hz, zero_mul] at hmul
        omega
      exact Nat.one_le_iff_ne_zero.mpr hne
    · exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hn.2)

private lemma card_Icc_mod_pos (X M r : ℕ) (hM : 0 < M) (hr0 : 0 < r) (hr : r < M) (hX : r ≤ X) :
    ((Finset.Icc 1 X).filter (fun n => n % M = r)).card = (X - r) / M + 1 := by
  symm
  have h1 : (Finset.range ((X - r) / M + 1)).card = (X - r) / M + 1 := by simp
  rw [← h1]
  refine Finset.card_bij (fun k _ => k * M + r) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hk_le : k ≤ (X - r) / M := by omega
    have hmul : k * M ≤ X - r :=
      (Nat.mul_le_mul_right M hk_le).trans (Nat.div_mul_le_self (X - r) M)
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  · intro k₁ _ k₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hM (by omega)
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hdiv : M * (n / M) + n % M = n := Nat.div_add_mod n M
    have hnr : r ≤ n := by omega
    have hsub : n - r = (n / M) * M := by
      have : n = (n / M) * M + r := by linarith [hn.2, mul_comm M (n / M)]
      omega
    refine ⟨n / M, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hle : n / M ≤ (X - r) / M := by
        have h2 : n / M = (n - r) / M := by
          rw [hsub, Nat.mul_div_cancel _ hM]
        rw [h2]
        exact Nat.div_le_div_right (by omega)
      omega
    · linarith [hn.2, mul_comm M (n / M)]

private lemma card_Icc_mod_sub_div_le (X M r : ℕ) (hM : 0 < M) (hr : r < M) :
    |(((Finset.Icc 1 X).filter (fun n => n % M = r)).card : ℝ) - (X : ℝ) / (M : ℝ)| ≤ 1 := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [abs_le]
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [card_Icc_mod_zero X M hM]
    have hlo : ((X / M : ℕ) : ℝ) * (M : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self X M
    have hhi : (X : ℝ) < (((X / M : ℕ) : ℝ) + 1) * (M : ℝ) := by
      have hlt : X < (X / M + 1) * M := by
        have := Nat.lt_mul_div_succ X hM
        nlinarith
      exact_mod_cast hlt
    constructor
    · have hdiv : (X : ℝ) / (M : ℝ) < ((X / M : ℕ) : ℝ) + 1 := (div_lt_iff₀ hMr).mpr hhi
      linarith
    · have hdiv : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := (le_div_iff₀ hMr).mpr hlo
      linarith
  · by_cases hX : r ≤ X
    · rw [card_Icc_mod_pos X M r hM hr0 hr hX]
      have hlo : (((X - r) / M : ℕ) : ℝ) * (M : ℝ) ≤ (X : ℝ) - (r : ℝ) := by
        have h1 : ((X - r) / M) * M ≤ X - r := Nat.div_mul_le_self (X - r) M
        have h2 : (((X - r) / M) * M : ℕ) ≤ X - r := h1
        have h3 : ((((X - r) / M) * M : ℕ) : ℝ) ≤ ((X - r : ℕ) : ℝ) := by exact_mod_cast h2
        rw [Nat.cast_mul, Nat.cast_sub hX] at h3
        exact h3
      have hhi : (X : ℝ) - (r : ℝ) < ((((X - r) / M : ℕ) : ℝ) + 1) * (M : ℝ) := by
        have hlt : X - r < ((X - r) / M + 1) * M := by
          have := Nat.lt_mul_div_succ (X - r) hM
          nlinarith
        have h3 : ((X - r : ℕ) : ℝ) < ((((X - r) / M + 1) * M : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [Nat.cast_sub hX, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h3
        exact h3
      have hrr : (r : ℝ) < (M : ℝ) := by exact_mod_cast hr
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
      push_cast
      constructor
      · have hdiv : (X : ℝ) / (M : ℝ) ≤ (((X - r) / M : ℕ) : ℝ) + 1 + 1 := by
          rw [div_le_iff₀ hMr]; linarith
        linarith
      · have hdiv : (((X - r) / M : ℕ) : ℝ) + 1 - 1 ≤ (X : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ hMr]; linarith
        linarith
    · have hempty : ((Finset.Icc 1 X).filter (fun n => n % M = r)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn
        rw [Finset.mem_Icc] at hn
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub]
      have hXM : (X : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hMr]
        exact_mod_cast (show X ≤ M by omega)
      have hnonneg : (0 : ℝ) ≤ (X : ℝ) / (M : ℝ) := by positivity
      constructor <;> linarith

private lemma card_Icc_mod_le (X M r : ℕ) (hM : 0 < M) (hr : r < M) :
    (((Finset.Icc 1 X).filter (fun n => n % M = r)).card : ℝ) ≤ (X : ℝ) / (M : ℝ) + 1 := by
  have h := (abs_le.mp (card_Icc_mod_sub_div_le X M r hM hr)).2
  linarith

private lemma exists_mod_of_dvd_mul_sub_one (p m : ℕ) (hp : 0 < p) (hm : 1 < m)
    (hcop : p.Coprime m) :
    ∃ r < m, ∀ q : ℕ, 1 ≤ q → (m ∣ p * q - 1 ↔ q % m = r) := by
  have : NeZero m := ⟨by omega⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime p hcop
  refine ⟨(u⁻¹ : (ZMod m)ˣ).val.val, ZMod.val_lt _, ?_⟩
  intro q hq
  have hpq1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h1 : m ∣ p * q - 1 ↔ ((p * q - 1 : ℕ) : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff (p * q - 1) m).symm
  rw [h1, Nat.cast_sub hpq1, Nat.cast_mul, Nat.cast_one, sub_eq_zero]
  have hu : (u : ZMod m) = (p : ZMod m) := by simp [u, ZMod.coe_unitOfCoprime]
  have h2 : (p : ZMod m) * (q : ZMod m) = 1 ↔ (q : ZMod m) = (u⁻¹ : (ZMod m)ˣ).val := by
    rw [← hu]
    constructor
    · intro h
      calc (q : ZMod m) = (u⁻¹ : (ZMod m)ˣ).val * ((u : ZMod m) * (q : ZMod m)) := by
            rw [← mul_assoc]; simp
        _ = (u⁻¹ : (ZMod m)ˣ).val := by rw [h, mul_one]
    · intro h
      rw [h]; simp
  rw [h2]
  have h3 : (q : ZMod m) = ((u⁻¹ : (ZMod m)ˣ).val.val : ZMod m) ↔
      q % m = (u⁻¹ : (ZMod m)ˣ).val.val % m := ZMod.natCast_eq_natCast_iff' q _ m
  rw [ZMod.natCast_zmod_val] at h3
  rw [h3, Nat.mod_eq_of_lt (ZMod.val_lt _)]

private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ d ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have hsub : ∀ n : ℕ, a ≤ n →
      ∑ d ∈ Finset.Icc (a + 1) n, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / (a : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : a ≤ m
      · have hsplit : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hih := ih hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ hmpos.ne' hm1pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      · have hma : m + 1 = a := by omega
        have hempty : Finset.Icc (a + 1) (m + 1) = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty, hma, sub_self]
  by_cases hb : a ≤ b
  · have h := hsub b hb
    have hnonneg : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have hempty : Finset.Icc (a + 1) b = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    positivity

/-! ### Section 2: Harmonic Sum and Lower Bound for Selberg's `S(d, z)` -/

private lemma log_le_harmonic (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  induction z with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hstep : Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m : ℝ) + 1) ≤
        1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rw [← Real.log_div (by linarith) hm1.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (m : ℝ) + 1 + 1) hm1)
      have hdiv : ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
        field_simp; ring
      linarith
    linarith

private lemma half_harmonic_le_coprime_harmonic (d z : ℕ) (hd : 2 ≤ d) :
    (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => ¬ d ∣ n), (1 : ℝ) / (n : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 z) (fun n => d ∣ n)
    (fun n => (1 : ℝ) / (n : ℝ))
  have hd_part : ∑ n ∈ (Finset.Icc 1 z).filter (fun n => d ∣ n), (1 : ℝ) / (n : ℝ) =
      (1 / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 (z / d), (1 : ℝ) / (k : ℝ) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · calc d * k ≤ d * (z / d) := Nat.mul_le_mul_left d hk.2
          _ ≤ z := Nat.mul_div_le z d
    · intro k₁ _ k₂ _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      refine ⟨n / d, ?_, Nat.mul_div_cancel' hn.2⟩
      rw [Finset.mem_Icc]
      have hne : n / d ≠ 0 := by
        intro hz
        have := Nat.mul_div_cancel' hn.2
        rw [hz, mul_zero] at this
        omega
      exact ⟨Nat.one_le_iff_ne_zero.mpr hne, Nat.div_le_div_right hn.1.2⟩
    · intro k _
      push_cast
      ring
  have hsub : Finset.Icc 1 (z / d) ⊆ Finset.Icc 1 z := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    exact ⟨hk.1, hk.2.trans (Nat.div_le_self z d)⟩
  have hsum_le : ∑ k ∈ Finset.Icc 1 (z / d), (1 : ℝ) / (k : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hd_inv : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div (by exact_mod_cast (show 0 < d by omega)) (by norm_num)]
    exact_mod_cast hd
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h1 : ∑ n ∈ (Finset.Icc 1 z).filter (fun n => d ∣ n), (1 : ℝ) / (n : ℝ) ≤
      (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
    rw [hd_part]
    calc (1 / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 (z / d), (1 : ℝ) / (k : ℝ)
        ≤ (1 / (d : ℝ)) * ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) :=
          mul_le_mul_of_nonneg_right hd_inv hsum_nonneg
  linarith

private lemma geom_sum_inv_prime_le (q M : ℕ) (hq : 2 ≤ q) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((q : ℝ) ^ k) ≤ 1 / ((q : ℝ) - 1) := by
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have heq : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((q : ℝ) ^ k) =
      (1 - 1 / ((q : ℝ) ^ M)) / ((q : ℝ) - 1) := by
    induction M with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      have hqm : (q : ℝ) ^ m ≠ 0 := pow_ne_zero m hq0.ne'
      have hqm1 : (q : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hq0.ne'
      field_simp [hq1.ne', hqm, hqm1]
      ring
  rw [heq, div_le_div_iff_of_pos_right hq1]
  have : (0 : ℝ) ≤ 1 / ((q : ℝ) ^ M) := by positivity
  linarith

private lemma sum_inv_of_primeFactors_eq_le (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (M : ℕ) :
    ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n.primeFactors = S), (1 : ℝ) / (n : ℝ) ≤
      ∏ q ∈ S, (1 : ℝ) / ((q : ℝ) - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_singleton]
      by_contra hne
      have hne0 : n ≠ 0 := by omega
      have hmem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd n, hne0⟩
      rw [hn.2] at hmem
      exact Finset.notMem_empty _ hmem
    calc ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n.primeFactors = ∅), (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert q S hq_not_mem ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hq_not_mem]
    let A := (Finset.Icc 1 M).filter (fun n => n.primeFactors = insert q S)
    let B := (Finset.Icc 1 M) ×ˢ ((Finset.Icc 1 M).filter (fun m => m.primeFactors = S))
    let f : ℕ → ℕ × ℕ := fun n => (n.factorization q, n / q ^ (n.factorization q))
    have hf_maps : ∀ n ∈ A, f n ∈ B := by
      intro n hn
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hq_in : q ∈ n.primeFactors := by rw [hn.2]; exact Finset.mem_insert_self q S
      have hk_pos : 1 ≤ n.factorization q := by
        have := Nat.Prime.dvd_iff_one_le_factorization hq hn0
        exact this.mp (Nat.dvd_of_mem_primeFactors hq_in)
      have hdvd : q ^ (n.factorization q) ∣ n := Nat.ordProj_dvd n q
      have hk_le : n.factorization q ≤ M := by
        have h1 : n.factorization q < 2 ^ (n.factorization q) := Nat.lt_two_pow_self
        have h2 : 2 ^ (n.factorization q) ≤ q ^ (n.factorization q) :=
          Nat.pow_le_pow_left hq.two_le _
        have h3 : q ^ (n.factorization q) ≤ n := Nat.le_of_dvd (by omega) hdvd
        omega
      set k := n.factorization q
      set m := n / q ^ k
      have hmul : q ^ k * m = n := Nat.mul_div_cancel' hdvd
      have hm_pos : 1 ≤ m :=
        Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hmul; omega
      have hm_le : m ≤ M := (Nat.div_le_self n _).trans hn.1.2
      have hq_ndvd_m : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn0
      have hm_pf : m.primeFactors = S := by
        ext r
        constructor
        · intro hr
          have hr' := Nat.mem_primeFactors.mp hr
          have hr_in_n : r ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr'.1, hr'.2.1.trans (by rw [← hmul]; exact dvd_mul_left m _), hn0⟩
          rw [hn.2, Finset.mem_insert] at hr_in_n
          rcases hr_in_n with rfl | hrS
          · exact absurd hr'.2.1 hq_ndvd_m
          · exact hrS
        · intro hrS
          have hr_prime : r.Prime := hS' r hrS
          have hr_ne_q : r ≠ q := fun heq => hq_not_mem (heq ▸ hrS)
          have hr_in_n : r ∈ n.primeFactors := by rw [hn.2]; exact Finset.mem_insert_of_mem hrS
          have hr_dvd_n : r ∣ q ^ k * m := by rw [hmul]; exact Nat.dvd_of_mem_primeFactors hr_in_n
          have hcop : r.Coprime (q ^ k) :=
            ((Nat.coprime_primes hr_prime hq).mpr hr_ne_q).pow_right k
          have hr_dvd_m : r ∣ m := hcop.dvd_of_dvd_mul_left hr_dvd_n
          exact Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_m, by omega⟩
      simp only [B, f, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]
      exact ⟨⟨hk_pos, hk_le⟩, ⟨⟨hm_pos, hm_le⟩, hm_pf⟩⟩
    have hf_inj : Set.InjOn f A := by
      intro n₁ _ n₂ _ heq
      have h1 : q ^ (n₁.factorization q) * (n₁ / q ^ (n₁.factorization q)) = n₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ q)
      have h2 : q ^ (n₂.factorization q) * (n₂ / q ^ (n₂.factorization q)) = n₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ q)
      have hk := congrArg Prod.fst heq
      have hm := congrArg Prod.snd heq
      dsimp only [f] at hk hm
      rw [← h1, ← h2, hm, hk]
    have hsum_img : ∑ n ∈ A, (1 : ℝ) / (n : ℝ) =
        ∑ p ∈ A.image f, (1 : ℝ) / ((q : ℝ) ^ p.1) * ((1 : ℝ) / (p.2 : ℝ)) := by
      rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hmul : q ^ (n.factorization q) * (n / q ^ (n.factorization q)) = n :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
      have hmulR : ((q : ℝ) ^ (n.factorization q)) * ((n / q ^ (n.factorization q) : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hmul
      dsimp only [f]
      rw [← hmulR]
      ring
    have hsub_img : A.image f ⊆ B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      exact hf_maps n hn
    calc ∑ n ∈ A, (1 : ℝ) / (n : ℝ)
        = ∑ p ∈ A.image f, (1 : ℝ) / ((q : ℝ) ^ p.1) * ((1 : ℝ) / (p.2 : ℝ)) := hsum_img
      _ ≤ ∑ p ∈ B, (1 : ℝ) / ((q : ℝ) ^ p.1) * ((1 : ℝ) / (p.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
      _ = (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((q : ℝ) ^ k)) *
            (∑ m ∈ (Finset.Icc 1 M).filter (fun m => m.primeFactors = S), (1 : ℝ) / (m : ℝ)) := by
          rw [Finset.sum_product]
          dsimp only
          rw [← Finset.sum_mul_sum]
      _ ≤ (1 / ((q : ℝ) - 1)) * ∏ r ∈ S, (1 : ℝ) / ((r : ℝ) - 1) := by
          refine mul_le_mul (geom_sum_inv_prime_le q M hq.two_le) (ih hS') ?_ ?_
          · exact Finset.sum_nonneg (fun _ _ => by positivity)
          · have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
            exact div_nonneg (by norm_num) (by linarith)

private def sieveSet (d z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun r => Squarefree r ∧ ¬ d ∣ r)

private noncomputable def selbergS (d z : ℕ) : ℝ :=
  ∑ r ∈ sieveSet d z, (1 : ℝ) / (Nat.totient r : ℝ)

private lemma one_mem_sieveSet {d z : ℕ} (hd : 2 ≤ d) (hz : 1 ≤ z) :
    1 ∈ sieveSet d z := by
  simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨le_rfl, hz⟩, squarefree_one, ?_⟩
  intro h
  have := Nat.le_of_dvd (by norm_num) h
  omega

private lemma mem_sieveSet_of_dvd {d z r k : ℕ} (hr : r ∈ sieveSet d z) (hk : k ∣ r) :
    k ∈ sieveSet d z := by
  simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
  have hk_pos : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, zero_dvd_iff] at hk
    omega
  have hk_le : k ≤ z := (Nat.le_of_dvd (by omega) hk).trans hr.1.2
  exact ⟨⟨hk_pos, hk_le⟩, hr.2.1.squarefree_of_dvd hk, fun hdvd => hr.2.2 (hdvd.trans hk)⟩

private lemma selbergS_pos {d z : ℕ} (hd : 2 ≤ d) (hz : 1 ≤ z) :
    0 < selbergS d z := by
  have h1 : (1 : ℝ) ≤ selbergS d z := by
    have hmem := one_mem_sieveSet hd hz
    calc (1 : ℝ) = (1 : ℝ) / (Nat.totient 1 : ℝ) := by simp
      _ ≤ ∑ r ∈ sieveSet d z, (1 : ℝ) / (Nat.totient r : ℝ) :=
          Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
            (fun _ _ => by positivity) hmem
  linarith

private lemma prod_primeFactors_of_squarefree {r : ℕ} (hr : Squarefree r) :
    ∏ q ∈ r.primeFactors, q = r := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hfact := Nat.prod_factorization_pow_eq_self hr0
  conv_rhs => rw [← hfact, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hdvd : q ∣ r := Nat.dvd_of_mem_primeFactors hq
  have hle : r.factorization q ≤ 1 := by
    by_contra hgt
    have hsq : q * q ∣ r := by
      have h2 : q ^ 2 ∣ r := (hqp.pow_dvd_iff_le_factorization hr0).mpr (by omega)
      simpa [sq] using h2
    have hq1 := Nat.isUnit_iff.mp (hr q hsq)
    have hq2 := hqp.two_le
    omega
  have hge : 1 ≤ r.factorization q :=
    (hqp.dvd_iff_one_le_factorization hr0).mp hdvd
  have heq : r.factorization q = 1 := by omega
  rw [heq, pow_one]

private lemma totient_eq_prod_sub_one_of_squarefree {r : ℕ} (hr : Squarefree r) :
    (Nat.totient r : ℝ) = ∏ q ∈ r.primeFactors, ((q : ℝ) - 1) := by
  have hmul := Nat.totient_mul_prod_primeFactors r
  rw [prod_primeFactors_of_squarefree hr] at hmul
  have hr0 : r ≠ 0 := hr.ne_zero
  have hnat : Nat.totient r = ∏ q ∈ r.primeFactors, (q - 1) :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr0) (by rw [hmul, mul_comm])
  rw [hnat, Nat.cast_prod]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rw [Nat.cast_sub hqp.one_le, Nat.cast_one]

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq_not_mem ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hq_not_mem]
    have hcop : q.Coprime (∏ r ∈ S, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      exact (Nat.coprime_primes hq (hS' r hr)).mpr (fun heq => hq_not_mem (heq ▸ hr))
    exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, ih hS'⟩

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq_not_mem ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hprod_ne : ∏ r ∈ S, r ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr => (hS' r hr).ne_zero
    rw [Finset.prod_insert hq_not_mem, Nat.primeFactors_mul hq.ne_zero hprod_ne,
      hq.primeFactors, ih hS']
    ext x; simp

private lemma half_log_le_selbergS (d z : ℕ) (hd : d.Prime) :
    (1 / 2 : ℝ) * Real.log ((z : ℝ) + 1) ≤ selbergS d z := by
  let rad : ℕ → ℕ := fun n => ∏ q ∈ n.primeFactors, q
  have hmaps : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => ¬ d ∣ n), rad n ∈ sieveSet d z := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hsf : Squarefree (rad n) :=
      squarefree_prod_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)
    have hdvd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hpos : 1 ≤ rad n := Nat.pos_of_ne_zero hsf.ne_zero
    have hle : rad n ≤ z := (Nat.le_of_dvd (by omega) hdvd).trans hn.1.2
    have hndvd : ¬ d ∣ rad n := fun h => hn.2 (h.trans hdvd)
    simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpos, hle⟩, hsf, hndvd⟩
  have h1 : (1 / 2 : ℝ) * Real.log ((z : ℝ) + 1) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => ¬ d ∣ n), (1 : ℝ) / (n : ℝ) := by
    calc (1 / 2 : ℝ) * Real.log ((z : ℝ) + 1)
        ≤ (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) :=
          mul_le_mul_of_nonneg_left (log_le_harmonic z) (by norm_num)
      _ ≤ ∑ n ∈ (Finset.Icc 1 z).filter (fun n => ¬ d ∣ n), (1 : ℝ) / (n : ℝ) :=
          half_harmonic_le_coprime_harmonic d z hd.two_le
  refine h1.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold selbergS
  refine Finset.sum_le_sum fun r hr => ?_
  simp only [sieveSet, Finset.mem_filter, Finset.mem_Icc] at hr
  have hsub : ((Finset.Icc 1 z).filter (fun n => ¬ d ∣ n)).filter (fun n => rad n = r) ⊆
      (Finset.Icc 1 z).filter (fun n => n.primeFactors = r.primeFactors) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1.1, ?_⟩
    have hpf : (rad n).primeFactors = n.primeFactors :=
      primeFactors_prod_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)
    rw [← hpf, hn.2]
  have hle1 : ∑ n ∈ ((Finset.Icc 1 z).filter (fun n => ¬ d ∣ n)).filter (fun n => rad n = r),
      (1 : ℝ) / (n : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors = r.primeFactors), (1 : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hle2 := sum_inv_of_primeFactors_eq_le r.primeFactors
    (fun q hq => Nat.prime_of_mem_primeFactors hq) z
  have hprod_eq : ∏ q ∈ r.primeFactors, (1 : ℝ) / ((q : ℝ) - 1) = (1 : ℝ) / (Nat.totient r : ℝ) := by
    rw [totient_eq_prod_sub_one_of_squarefree hr.2.1, Finset.prod_div_distrib, Finset.prod_const_one]
  linarith

/-! ### Section 3: Selberg's Upper-Bound Sieve -/

private noncomputable def selbergY (d z r : ℕ) : ℝ :=
  if r ∈ sieveSet d z then
    (ArithmeticFunction.moebius r : ℝ) / ((Nat.totient r : ℝ) * selbergS d z)
  else 0

private noncomputable def selbergLam (d z e : ℕ) : ℝ :=
  (e : ℝ) * ∑ r ∈ (sieveSet d z).filter (fun r => e ∣ r),
    (ArithmeticFunction.moebius (r / e) : ℝ) * selbergY d z r

private lemma selbergLam_one (d z : ℕ) (hd : 2 ≤ d) (hz : 1 ≤ z) :
    selbergLam d z 1 = 1 := by
  have hS : selbergS d z ≠ 0 := (selbergS_pos hd hz).ne'
  unfold selbergLam
  simp only [Nat.cast_one, one_mul, one_dvd, Finset.filter_true, Nat.div_one]
  have hterm : ∀ r ∈ sieveSet d z,
      (ArithmeticFunction.moebius r : ℝ) * selbergY d z r =
        ((1 : ℝ) / (Nat.totient r : ℝ)) / selbergS d z := by
    intro r hr
    have hsf : Squarefree r := (Finset.mem_filter.mp hr).2.1
    have hmu2 : ((ArithmeticFunction.moebius r : ℝ)) ^ 2 = 1 := by
      have := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      exact_mod_cast this
    simp only [selbergY, hr, ite_true]
    have : (ArithmeticFunction.moebius r : ℝ) *
        ((ArithmeticFunction.moebius r : ℝ) / ((Nat.totient r : ℝ) * selbergS d z)) =
        ((ArithmeticFunction.moebius r : ℝ) ^ 2) / ((Nat.totient r : ℝ) * selbergS d z) := by ring
    rw [this, hmu2]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  change selbergS d z / selbergS d z = 1
  exact div_self hS

private lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ m.divisors, (ArithmeticFunction.moebius t : ℝ) = if m = 1 then 1 else 0 := by
  have hint : ∑ t ∈ m.divisors, (ArithmeticFunction.moebius t : ℤ) = if m = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h
    rw [← h]
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y =>
      ArithmeticFunction.moebius x * ((if y = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hm0 : m ≠ 0 := by omega
    have htdvd : t ∣ m := Nat.dvd_of_mem_divisors ht
    have hdiv_ne : m / t ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' htdvd
      rw [h0, mul_zero] at this
      omega
    simp [hdiv_ne]
  have hcast : ((∑ t ∈ m.divisors, (ArithmeticFunction.moebius t : ℤ) : ℤ) : ℝ) =
      ((if m = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hint
  push_cast at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

private lemma selbergLam_inversion (d z k : ℕ) (hk : k ∈ sieveSet d z) :
    ∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e), selbergLam d z e / (e : ℝ) =
      selbergY d z k := by
  have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hcancel : ∀ e ∈ (sieveSet d z).filter (fun e => k ∣ e),
      selbergLam d z e / (e : ℝ) =
        ∑ r ∈ (sieveSet d z).filter (fun r => e ∣ r),
          (ArithmeticFunction.moebius (r / e) : ℝ) * selbergY d z r := by
    intro e he
    have he_pos : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1
    have he0 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold selbergLam
    exact mul_div_cancel_left₀ _ he0
  rw [Finset.sum_congr rfl hcancel]
  -- Swap sums over e and r
  have hswap :
      ∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e),
        ∑ r ∈ (sieveSet d z).filter (fun r => e ∣ r),
          (ArithmeticFunction.moebius (r / e) : ℝ) * selbergY d z r =
      ∑ r ∈ (sieveSet d z).filter (fun r => k ∣ r),
        (∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e ∧ e ∣ r),
          (ArithmeticFunction.moebius (r / e) : ℝ)) * selbergY d z r := by
    trans (∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e),
      ∑ r ∈ (sieveSet d z).filter (fun r => k ∣ r),
        if e ∣ r then (ArithmeticFunction.moebius (r / e) : ℝ) * selbergY d z r else 0)
    · refine Finset.sum_congr rfl fun e he => ?_
      have hke : k ∣ e := (Finset.mem_filter.mp he).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hr, her⟩ => ⟨⟨hr, hke.trans her⟩, her⟩, fun ⟨⟨hr, _⟩, her⟩ => ⟨hr, her⟩⟩
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [Finset.mem_filter]
      tauto
  rw [hswap]
  have hinner : ∀ r ∈ (sieveSet d z).filter (fun r => k ∣ r),
      (∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e ∧ e ∣ r),
        (ArithmeticFunction.moebius (r / e) : ℝ)) * selbergY d z r =
      if r = k then selbergY d z k else 0 := by
    intro r hr
    have hrD : r ∈ sieveSet d z := (Finset.mem_filter.mp hr).1
    have hkr : k ∣ r := (Finset.mem_filter.mp hr).2
    have hr_pos : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrD).1).1
    have hrk_pos : 1 ≤ r / k := by
      have := Nat.mul_div_cancel' hkr
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at this; omega
    have hbij : ∑ e ∈ (sieveSet d z).filter (fun e => k ∣ e ∧ e ∣ r),
        (ArithmeticFunction.moebius (r / e) : ℝ) =
        ∑ t ∈ (r / k).divisors, (ArithmeticFunction.moebius t : ℝ) := by
      refine Finset.sum_bij (fun e _ => r / e) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e he
        simp only [Finset.mem_filter] at he
        rw [Nat.mem_divisors]
        refine ⟨?_, by omega⟩
        obtain ⟨u, rfl⟩ := he.2.1
        obtain ⟨v, hv⟩ := he.2.2
        have hv' : r / k = u * v := by
          rw [hv, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
        have hre : r / (k * u) = v := by
          rw [hv, Nat.mul_div_cancel_left _ (by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp he.1).1).1; omega)]
        rw [hv', hre]
        exact dvd_mul_left v u
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_filter] at he₁ he₂
        have h1 : e₁ * (r / e₁) = r := Nat.mul_div_cancel' he₁.2.2
        have h2 : e₂ * (r / e₂) = r := Nat.mul_div_cancel' he₂.2.2
        have hpos : 0 < r / e₁ :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; omega
        exact Nat.eq_of_mul_eq_mul_right hpos
          (calc e₁ * (r / e₁) = r := h1
            _ = e₂ * (r / e₂) := h2.symm
            _ = e₂ * (r / e₁) := by rw [heq])
      · intro t ht
        have htdvd : t ∣ r / k := Nat.dvd_of_mem_divisors ht
        have ht_pos : 0 < t := Nat.pos_of_mem_divisors ht
        let e := r / t
        have ht_dvd_r : t ∣ r := by
          obtain ⟨v, hv⟩ := htdvd
          exact ⟨k * v, by rw [← Nat.mul_div_cancel' hkr, hv]; ring⟩
        have he_dvd_r : e ∣ r := Nat.div_dvd_of_dvd ht_dvd_r
        have hk_dvd_e : k ∣ e := by
          obtain ⟨v, hv⟩ := htdvd
          have hmul : r = t * (k * v) := by rw [← Nat.mul_div_cancel' hkr, hv]; ring
          refine ⟨v, ?_⟩
          show r / t = k * v
          rw [hmul, Nat.mul_div_cancel_left _ ht_pos]
        have heD : e ∈ sieveSet d z := mem_sieveSet_of_dvd hrD he_dvd_r
        refine ⟨e, Finset.mem_filter.mpr ⟨heD, hk_dvd_e, he_dvd_r⟩, ?_⟩
        exact Nat.div_div_self ht_dvd_r (by omega)
    rw [hbij, sum_moebius_divisors (r / k) hrk_pos]
    by_cases hrk1 : r / k = 1
    · have hr_eq : r = k := by
        have := Nat.mul_div_cancel' hkr
        rw [hrk1, mul_one] at this
        exact this.symm
      rw [if_pos hrk1, if_pos hr_eq, one_mul, hr_eq]
    · have hr_ne : r ≠ k := by
        intro heq; subst heq; rw [Nat.div_self (by omega)] at hrk1; exact hrk1 rfl
      rw [if_neg hrk1, if_neg hr_ne, zero_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [hk]

private lemma selberg_diag (d z : ℕ) (hd : 2 ≤ d) (hz : 1 ≤ z) :
    ∑ e₁ ∈ sieveSet d z, ∑ e₂ ∈ sieveSet d z,
      selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ) =
      1 / selbergS d z := by
  let D := sieveSet d z
  have hS : selbergS d z ≠ 0 := (selbergS_pos hd hz).ne'
  have hlcm : ∀ e₁ ∈ D, ∀ e₂ ∈ D,
      selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ) =
        ∑ k ∈ D, if k ∣ e₁ ∧ k ∣ e₂ then
          (Nat.totient k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))
        else 0 := by
    intro e₁ he₁ e₂ he₂
    have he₁_pos : 1 ≤ e₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₁).1).1
    have he₂_pos : 1 ≤ e₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₂).1).1
    have he₁R : (e₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he₂R : (e₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlcm_mul : (Nat.gcd e₁ e₂ : ℝ) * (Nat.lcm e₁ e₂ : ℝ) = (e₁ : ℝ) * (e₂ : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm e₁ e₂
    have hlcm_ne : (Nat.lcm e₁ e₂ : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))
    have hgcd_sum : (Nat.gcd e₁ e₂ : ℝ) = ∑ k ∈ (Nat.gcd e₁ e₂).divisors, (Nat.totient k : ℝ) := by
      exact_mod_cast (Nat.sum_totient (Nat.gcd e₁ e₂)).symm
    have hdiv_eq : D.filter (fun k => k ∣ e₁ ∧ k ∣ e₂) = (Nat.gcd e₁ e₂).divisors := by
      ext k
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have hgcd_ne : Nat.gcd e₁ e₂ ≠ 0 := Nat.gcd_ne_zero_left (by omega)
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨Nat.dvd_gcd h1 h2, hgcd_ne⟩
      · rintro ⟨hk, _⟩
        have h1 : k ∣ e₁ := hk.trans (Nat.gcd_dvd_left e₁ e₂)
        have h2 : k ∣ e₂ := hk.trans (Nat.gcd_dvd_right e₁ e₂)
        exact ⟨mem_sieveSet_of_dvd he₁ h1, h1, h2⟩
    rw [← Finset.sum_filter, hdiv_eq]
    have hfactor : ∑ k ∈ (Nat.gcd e₁ e₂).divisors,
        (Nat.totient k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ)) =
        (∑ k ∈ (Nat.gcd e₁ e₂).divisors, (Nat.totient k : ℝ)) *
          ((selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfactor, ← hgcd_sum]
    field_simp [he₁R, he₂R, hlcm_ne]
    linear_combination (selbergLam d z e₁ * selbergLam d z e₂) * hlcm_mul.symm
  calc ∑ e₁ ∈ D, ∑ e₂ ∈ D, selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ)
      = ∑ e₁ ∈ D, ∑ e₂ ∈ D, ∑ k ∈ D,
          if k ∣ e₁ ∧ k ∣ e₂ then
            (Nat.totient k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))
          else 0 := by
        refine Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => hlcm e₁ he₁ e₂ he₂
    _ = ∑ k ∈ D, ∑ e₁ ∈ D, ∑ e₂ ∈ D,
          if k ∣ e₁ ∧ k ∣ e₂ then
            (Nat.totient k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))
          else 0 := by
        trans ∑ e₁ ∈ D, ∑ k ∈ D, ∑ e₂ ∈ D,
            if k ∣ e₁ ∧ k ∣ e₂ then
              (Nat.totient k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))
            else 0
        · refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
    _ = ∑ k ∈ D, (Nat.totient k : ℝ) *
          (∑ e₁ ∈ D.filter (fun e => k ∣ e), selbergLam d z e₁ / (e₁ : ℝ)) *
          (∑ e₂ ∈ D.filter (fun e => k ∣ e), selbergLam d z e₂ / (e₂ : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hinner : ∀ e₁ ∈ D,
            (∑ e₂ ∈ D, if k ∣ e₁ ∧ k ∣ e₂ then
              (Nat.totient k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) * (selbergLam d z e₂ / (e₂ : ℝ))
            else 0) =
            if k ∣ e₁ then
              (Nat.totient k : ℝ) * (selbergLam d z e₁ / (e₁ : ℝ)) *
                (∑ e₂ ∈ D.filter (fun e => k ∣ e), selbergLam d z e₂ / (e₂ : ℝ))
            else 0 := by
          intro e₁ _
          by_cases h1 : k ∣ e₁
          · simp only [h1, true_and, ite_true, ← Finset.sum_filter, Finset.mul_sum]
          · simp only [h1, false_and, ite_false, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = ∑ k ∈ D, (Nat.totient k : ℝ) * selbergY d z k * selbergY d z k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [selbergLam_inversion d z k hk]
    _ = ∑ k ∈ D, ((1 : ℝ) / (Nat.totient k : ℝ)) / (selbergS d z) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ∈ sieveSet d z := hk
        have hsf : Squarefree k := (Finset.mem_filter.mp hk).2.1
        have hk_pos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have hphi_ne : (Nat.totient k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hk_pos).ne'
        have hmu2 : (ArithmeticFunction.moebius k : ℝ) ^ 2 = 1 := by
          have := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
          exact_mod_cast this
        simp only [selbergY, hk', ite_true]
        field_simp [hphi_ne, hS]
        linear_combination hmu2
    _ = 1 / selbergS d z := by
        rw [← Finset.sum_div]
        change selbergS d z / (selbergS d z) ^ 2 = 1 / selbergS d z
        field_simp [hS]

private lemma div_totient_eq_sum_inv_totient {e : ℕ} (he : Squarefree e) :
    (e : ℝ) / (Nat.totient e : ℝ) = ∑ a ∈ e.divisors, (1 : ℝ) / (Nat.totient a : ℝ) := by
  have he0 : e ≠ 0 := he.ne_zero
  have hphi_ne : (Nat.totient e : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero he0)).ne'
  rw [div_eq_iff hphi_ne, Finset.sum_mul]
  have hterm : ∀ a ∈ e.divisors,
      (1 : ℝ) / (Nat.totient a : ℝ) * (Nat.totient e : ℝ) = (Nat.totient (e / a) : ℝ) := by
    intro a ha
    have hadvd : a ∣ e := Nat.dvd_of_mem_divisors ha
    have ha0 : a ≠ 0 := (Nat.pos_of_mem_divisors ha).ne'
    have hphi_a_ne : (Nat.totient a : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha0)).ne'
    have hcop : a.Coprime (e / a) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let g := a.gcd (e / a)
      have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a (e / a)
      have hg_dvd_ea : g ∣ e / a := Nat.gcd_dvd_right a (e / a)
      have hgsq : g * g ∣ e := by
        rw [← Nat.mul_div_cancel' hadvd]
        exact mul_dvd_mul hg_dvd_a hg_dvd_ea
      have hunit := he g hgsq
      exact hne (Nat.isUnit_iff.mp hunit)
    have hmul : Nat.totient e = Nat.totient a * Nat.totient (e / a) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hadvd]
      exact Nat.totient_mul hcop
    have hmulR : (Nat.totient e : ℝ) = (Nat.totient a : ℝ) * (Nat.totient (e / a) : ℝ) := by
      exact_mod_cast hmul
    rw [hmulR]
    field_simp [hphi_a_ne]
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ a ∈ e.divisors, (Nat.totient (e / a) : ℝ) =
      ∑ b ∈ e.divisors, (Nat.totient b : ℝ) := by
    refine Finset.sum_bij (fun a _ => e / a) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha), he0⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha₁)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha₂)
      have hpos : 0 < e / a₁ :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; exact he0 h1.symm
      exact Nat.eq_of_mul_eq_mul_right hpos
        (calc a₁ * (e / a₁) = e := h1
          _ = a₂ * (e / a₂) := h2.symm
          _ = a₂ * (e / a₁) := by rw [heq])
    · intro b hb
      have hbdvd := Nat.dvd_of_mem_divisors hb
      exact ⟨e / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hbdvd, he0⟩,
        Nat.div_div_self hbdvd he0⟩
  rw [hbij]
  exact_mod_cast (Nat.sum_totient e).symm

private lemma abs_selbergLam_le_one (d z e : ℕ) (hd : d.Prime) (hz : 1 ≤ z)
    (he : e ∈ sieveSet d z) :
    |selbergLam d z e| ≤ 1 := by
  let D := sieveSet d z
  have hSpos : 0 < selbergS d z := selbergS_pos hd.two_le hz
  have he_info := Finset.mem_filter.mp he
  have he_sf : Squarefree e := he_info.2.1
  have he_ndvd : ¬ d ∣ e := he_info.2.2
  have he_pos : 1 ≤ e := (Finset.mem_Icc.mp he_info.1).1
  let T := D.filter (fun t => t ≤ z / e ∧ e.Coprime t)
  have hlam_eq : selbergLam d z e =
      ((ArithmeticFunction.moebius e : ℝ) / selbergS d z) *
        ((e : ℝ) / (Nat.totient e : ℝ)) *
        (∑ t ∈ T, (1 : ℝ) / (Nat.totient t : ℝ)) := by
    unfold selbergLam
    have hbij : ∑ r ∈ D.filter (fun r => e ∣ r),
        (ArithmeticFunction.moebius (r / e) : ℝ) * selbergY d z r =
        ∑ t ∈ T, ((ArithmeticFunction.moebius e : ℝ) /
          ((Nat.totient e : ℝ) * selbergS d z)) * ((1 : ℝ) / (Nat.totient t : ℝ)) := by
      refine Finset.sum_bij (fun r _ => r / e) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter] at hr
        have hr_info := Finset.mem_filter.mp hr.1
        have hmul : e * (r / e) = r := Nat.mul_div_cancel' hr.2
        have htD : r / e ∈ D := mem_sieveSet_of_dvd hr.1 (Nat.div_dvd_of_dvd hr.2)
        have htle : r / e ≤ z / e := Nat.div_le_div_right (Finset.mem_Icc.mp hr_info.1).2
        have hcop : e.Coprime (r / e) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          let g := e.gcd (r / e)
          have hgsq : g * g ∣ r := by
            rw [← hmul]; exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
          exact hne (Nat.isUnit_iff.mp (hr_info.2.1 g hgsq))
        exact Finset.mem_filter.mpr ⟨htD, htle, hcop⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
        rw [← h1, ← h2, heq]
      · intro t ht
        simp only [T, Finset.mem_filter] at ht
        have ht_info := Finset.mem_filter.mp ht.1
        have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht_info.1).1
        have het_pos : 1 ≤ e * t := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        have het_le : e * t ≤ z := (Nat.mul_le_mul_left e ht.2.1).trans (Nat.mul_div_le z e)
        have het_sf : Squarefree (e * t) := (Nat.squarefree_mul ht.2.2).mpr ⟨he_sf, ht_info.2.1⟩
        have het_ndvd : ¬ d ∣ e * t := fun hdvd =>
          (hd.dvd_mul.mp hdvd).elim he_ndvd ht_info.2.2
        have hetD : e * t ∈ D :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨het_pos, het_le⟩, het_sf, het_ndvd⟩
        refine ⟨e * t, Finset.mem_filter.mpr ⟨hetD, dvd_mul_right e t⟩,
          Nat.mul_div_cancel_left t (by omega)⟩
      · intro r hr
        have hrD : r ∈ D := (Finset.mem_filter.mp hr).1
        have her : e ∣ r := (Finset.mem_filter.mp hr).2
        have hr_sf : Squarefree r := (Finset.mem_filter.mp hrD).2.1
        have hmul : e * (r / e) = r := Nat.mul_div_cancel' her
        have hcop : e.Coprime (r / e) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          let g := e.gcd (r / e)
          have hgsq : g * g ∣ r := by
            rw [← hmul]; exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
          exact hne (Nat.isUnit_iff.mp (hr_sf g hgsq))
        have ht_sf : Squarefree (r / e) := hr_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd her)
        have hmu_mul : ArithmeticFunction.moebius r =
            ArithmeticFunction.moebius e * ArithmeticFunction.moebius (r / e) := by
          conv_lhs => rw [← hmul]
          exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        have hmu_sq : (ArithmeticFunction.moebius (r / e) : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree ht_sf
        have hphi_mul : (Nat.totient r : ℝ) = (Nat.totient e : ℝ) * (Nat.totient (r / e) : ℝ) := by
          have : Nat.totient r = Nat.totient e * Nat.totient (r / e) := by
            conv_lhs => rw [← hmul]
            exact Nat.totient_mul hcop
          exact_mod_cast this
        have hrD' : r ∈ sieveSet d z := hrD
        simp only [selbergY, hrD', ite_true]
        rw [hmu_mul, Int.cast_mul, hphi_mul]
        have hre : (ArithmeticFunction.moebius (r / e) : ℝ) *
            ((ArithmeticFunction.moebius e : ℝ) * (ArithmeticFunction.moebius (r / e) : ℝ)) =
            (ArithmeticFunction.moebius e : ℝ) * (ArithmeticFunction.moebius (r / e) : ℝ) ^ 2 := by ring
        calc (ArithmeticFunction.moebius (r / e) : ℝ) *
              ((ArithmeticFunction.moebius e : ℝ) * (ArithmeticFunction.moebius (r / e) : ℝ) /
                ((Nat.totient e : ℝ) * (Nat.totient (r / e) : ℝ) * selbergS d z))
            = (ArithmeticFunction.moebius e : ℝ) * (ArithmeticFunction.moebius (r / e) : ℝ) ^ 2 /
                ((Nat.totient e : ℝ) * (Nat.totient (r / e) : ℝ) * selbergS d z) := by ring
          _ = (ArithmeticFunction.moebius e : ℝ) / ((Nat.totient e : ℝ) * selbergS d z) *
                (1 / (Nat.totient (r / e) : ℝ)) := by rw [hmu_sq]; ring
    rw [hbij, ← Finset.mul_sum]
    ring
  rw [hlam_eq, abs_mul, abs_mul, abs_div]
  have hmu_abs : |(ArithmeticFunction.moebius e : ℝ)| = 1 := by
    have := ArithmeticFunction.abs_moebius_eq_one_of_squarefree he_sf
    exact_mod_cast this
  rw [hmu_abs, abs_of_pos hSpos, div_totient_eq_sum_inv_totient he_sf]
  have hnonneg1 : 0 ≤ ∑ a ∈ e.divisors, (1 : ℝ) / (Nat.totient a : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hnonneg2 : 0 ≤ ∑ t ∈ T, (1 : ℝ) / (Nat.totient t : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  rw [abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2]
  -- Map (a, t) ↦ a * t injectively into D
  have hprod_le : (∑ a ∈ e.divisors, (1 : ℝ) / (Nat.totient a : ℝ)) *
      (∑ t ∈ T, (1 : ℝ) / (Nat.totient t : ℝ)) ≤ selbergS d z := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let P := e.divisors ×ˢ T
    have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ D := by
      rintro ⟨a, t⟩ hp
      simp only [P, T, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hp
      have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, zero_dvd_iff] at hp; exact hp.1.2 hp.1.1)
      have ha_le : a ≤ e := Nat.le_of_dvd (by omega) hp.1.1
      have ha_sf : Squarefree a := he_sf.squarefree_of_dvd hp.1.1
      have ha_ndvd : ¬ d ∣ a := fun h => he_ndvd (h.trans hp.1.1)
      have ht_info := Finset.mem_filter.mp hp.2.1
      have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht_info.1).1
      have hcop : a.Coprime t := hp.2.2.2.coprime_dvd_left hp.1.1
      have hpos : 1 ≤ a * t := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hle : a * t ≤ z := by
        calc a * t ≤ e * t := Nat.mul_le_mul_right t ha_le
          _ ≤ e * (z / e) := Nat.mul_le_mul_left e hp.2.2.1
          _ ≤ z := Nat.mul_div_le z e
      have hsf : Squarefree (a * t) := (Nat.squarefree_mul hcop).mpr ⟨ha_sf, ht_info.2.1⟩
      have hndvd : ¬ d ∣ a * t := fun h => (hd.dvd_mul.mp h).elim ha_ndvd ht_info.2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hsf, hndvd⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) P := by
      rintro ⟨a₁, t₁⟩ hp₁ ⟨a₂, t₂⟩ hp₂ heq
      simp only [Finset.mem_coe, P, T, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hp₁ hp₂
      dsimp only at heq
      have ha1_eq : (a₁ * t₁).gcd e = a₁ := by
        have hcop : t₁.Coprime e := hp₁.2.2.2.symm
        rw [hcop.gcd_mul_right_cancel a₁, Nat.gcd_eq_left hp₁.1.1]
      have ha2_eq : (a₂ * t₂).gcd e = a₂ := by
        have hcop : t₂.Coprime e := hp₂.2.2.2.symm
        rw [hcop.gcd_mul_right_cancel a₂, Nat.gcd_eq_left hp₂.1.1]
      have ha_eq : a₁ = a₂ := by rw [← ha1_eq, heq, ha2_eq]
      have ha1_pos : 0 < a₁ := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, zero_dvd_iff] at hp₁; exact hp₁.1.2 hp₁.1.1)
      have ht_eq : t₁ = t₂ := Nat.eq_of_mul_eq_mul_left ha1_pos (by rw [heq, ha_eq])
      exact Prod.ext ha_eq ht_eq
    have hrew : ∑ p ∈ P, (1 : ℝ) / (Nat.totient p.1 : ℝ) * ((1 : ℝ) / (Nat.totient p.2 : ℝ)) =
        ∑ r ∈ P.image (fun p : ℕ × ℕ => p.1 * p.2), (1 : ℝ) / (Nat.totient r : ℝ) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun ⟨a, t⟩ hp => ?_
      simp only [P, T, Finset.mem_product, Nat.mem_divisors, Finset.mem_filter] at hp
      have hcop : a.Coprime t := hp.2.2.2.coprime_dvd_left hp.1.1
      rw [Nat.totient_mul hcop, Nat.cast_mul]
      ring
    rw [hrew]
    unfold selbergS
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    exact hmaps p hp
  calc (1 / selbergS d z) * (∑ a ∈ e.divisors, (1 : ℝ) / (Nat.totient a : ℝ)) *
        (∑ t ∈ T, (1 : ℝ) / (Nat.totient t : ℝ))
      = (1 / selbergS d z) *
          ((∑ a ∈ e.divisors, (1 : ℝ) / (Nat.totient a : ℝ)) *
            (∑ t ∈ T, (1 : ℝ) / (Nat.totient t : ℝ))) := by ring
    _ ≤ (1 / selbergS d z) * selbergS d z :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 1 := one_div_mul_cancel hSpos.ne'

private lemma selberg_sieve_ap (d z X r₀ : ℕ) (hd : d.Prime) (hz : 1 ≤ z) (hr₀ : r₀ < d * d) :
    (((Finset.Icc 1 X).filter (fun q => q.Prime ∧ z < q ∧ q % (d * d) = r₀)).card : ℝ) ≤
      (X : ℝ) / (((d : ℝ) ^ 2) * selbergS d z) + (z : ℝ) ^ 2 := by
  let D := sieveSet d z
  let A := (Finset.Icc 1 X).filter (fun n => n % (d * d) = r₀)
  let Q := (Finset.Icc 1 X).filter (fun q => q.Prime ∧ z < q ∧ q % (d * d) = r₀)
  have hQ_sub : Q ⊆ A := by
    intro q hq
    simp only [Q, A, Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.2.2⟩
  have hQ_one : ∀ q ∈ Q, (∑ e ∈ D.filter (fun e => e ∣ q), selbergLam d z e) ^ 2 = 1 := by
    intro q hq
    simp only [Q, Finset.mem_filter] at hq
    have hfilt : D.filter (fun e => e ∣ q) = {1} := by
      ext e
      simp only [D, sieveSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hez⟩, _, _⟩, hedvd⟩
        rcases (Nat.dvd_prime hq.2.1).mp hedvd with rfl | rfl
        · rfl
        · omega
      · rintro rfl
        exact ⟨⟨⟨le_rfl, hz⟩, squarefree_one, fun h => hd.not_dvd_one h⟩, one_dvd q⟩
    rw [hfilt, Finset.sum_singleton, selbergLam_one d z hd.two_le hz, one_pow]
  have hle_sq : (Q.card : ℝ) ≤ ∑ n ∈ A, (∑ e ∈ D.filter (fun e => e ∣ n), selbergLam d z e) ^ 2 := by
    calc (Q.card : ℝ) = ∑ q ∈ Q, (1 : ℝ) := by simp
      _ = ∑ q ∈ Q, (∑ e ∈ D.filter (fun e => e ∣ q), selbergLam d z e) ^ 2 :=
          Finset.sum_congr rfl fun q hq => (hQ_one q hq).symm
      _ ≤ ∑ n ∈ A, (∑ e ∈ D.filter (fun e => e ∣ n), selbergLam d z e) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => sq_nonneg _)
  -- Expand the square and swap sums
  have hexpand : ∑ n ∈ A, (∑ e ∈ D.filter (fun e => e ∣ n), selbergLam d z e) ^ 2 =
      ∑ e₁ ∈ D, ∑ e₂ ∈ D, selbergLam d z e₁ * selbergLam d z e₂ *
        ((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ) := by
    have hstep1 : ∀ n ∈ A,
        (∑ e ∈ D.filter (fun e => e ∣ n), selbergLam d z e) ^ 2 =
        ∑ e₁ ∈ D, ∑ e₂ ∈ D,
          if Nat.lcm e₁ e₂ ∣ n then selbergLam d z e₁ * selbergLam d z e₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul_sum]
      trans ∑ e₁ ∈ D, ∑ e₂ ∈ D,
          if e₁ ∣ n ∧ e₂ ∣ n then selbergLam d z e₁ * selbergLam d z e₂ else 0
      · symm
        have hinner : ∀ e₁ ∈ D,
            (∑ e₂ ∈ D, if e₁ ∣ n ∧ e₂ ∣ n then selbergLam d z e₁ * selbergLam d z e₂ else 0) =
            if e₁ ∣ n then
              ∑ e₂ ∈ D.filter (fun e => e ∣ n), selbergLam d z e₁ * selbergLam d z e₂
            else 0 := by
          intro e₁ _
          by_cases h1 : e₁ ∣ n
          · simp only [h1, true_and, ite_true, ← Finset.sum_filter]
          · simp only [h1, false_and, ite_false, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      · refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
        simp only [Nat.lcm_dvd_iff]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- CRT estimate for each pair (e₁, e₂) ∈ D × D
  have hcrt : ∀ e₁ ∈ D, ∀ e₂ ∈ D,
      |((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ) -
        (X : ℝ) / ((d * d : ℕ) * (Nat.lcm e₁ e₂ : ℕ) : ℝ)| ≤ 1 := by
    intro e₁ he₁ e₂ he₂
    have he₁_ndvd : ¬ d ∣ e₁ := (Finset.mem_filter.mp he₁).2.2
    have he₂_ndvd : ¬ d ∣ e₂ := (Finset.mem_filter.mp he₂).2.2
    have he₁_pos : 1 ≤ e₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₁).1).1
    have he₂_pos : 1 ≤ e₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₂).1).1
    set L := Nat.lcm e₁ e₂
    have hL_pos : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hd_ndvd_L : ¬ d ∣ L := by
      intro hdvd
      have hd_dvd_mul : d ∣ e₁ * e₂ := hdvd.trans (Nat.lcm_dvd_mul e₁ e₂)
      exact (hd.dvd_mul.mp hd_dvd_mul).elim he₁_ndvd he₂_ndvd
    have hcop : (d * d).Coprime L :=
      ((hd.coprime_iff_not_dvd.mpr hd_ndvd_L).mul_left (hd.coprime_iff_not_dvd.mpr hd_ndvd_L))
    have hM_pos : 0 < d * d * L := Nat.mul_pos (Nat.mul_pos hd.pos hd.pos) hL_pos
    let cr := Nat.chineseRemainder hcop r₀ 0
    let r₁ := cr.val % (d * d * L)
    have hr₁_lt : r₁ < d * d * L := Nat.mod_lt _ hM_pos
    have hfilt_eq : A.filter (fun n => L ∣ n) =
        (Finset.Icc 1 X).filter (fun n => n % (d * d * L) = r₁) := by
      ext n
      simp only [A, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hn, hmod⟩, hLdvd⟩
        refine ⟨hn, ?_⟩
        have hc1 : n ≡ cr.val [MOD d * d] := by
          change n % (d * d) = cr.val % (d * d)
          rw [hmod, cr.property.1, Nat.mod_eq_of_lt hr₀]
        have hc2 : n ≡ cr.val [MOD L] := by
          change n % L = cr.val % L
          rw [Nat.mod_eq_zero_of_dvd hLdvd, cr.property.2, Nat.zero_mod]
        have hc : n ≡ cr.val [MOD d * d * L] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc1, hc2⟩
        exact hc
      · rintro ⟨hn, hmod⟩
        have hc : n ≡ cr.val [MOD d * d * L] := hmod
        have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hc
        refine ⟨⟨hn, ?_⟩, ?_⟩
        · rw [h12.1, cr.property.1, Nat.mod_eq_of_lt hr₀]
        · exact Nat.dvd_of_mod_eq_zero (by rw [h12.2, cr.property.2, Nat.zero_mod])
    rw [hfilt_eq]
    have hbound := card_Icc_mod_sub_div_le X (d * d * L) r₁ hM_pos hr₁_lt
    simpa [Nat.cast_mul] using hbound
  -- Combine main term + error term
  have hmain_err : ∑ e₁ ∈ D, ∑ e₂ ∈ D, selbergLam d z e₁ * selbergLam d z e₂ *
      ((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ) ≤
      (X : ℝ) / (((d : ℝ) ^ 2) * selbergS d z) + (z : ℝ) ^ 2 := by
    have hterm_le : ∀ e₁ ∈ D, ∀ e₂ ∈ D,
        selbergLam d z e₁ * selbergLam d z e₂ *
          ((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ) ≤
        ((X : ℝ) / ((d : ℝ) ^ 2)) *
          (selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ)) + 1 := by
      intro e₁ he₁ e₂ he₂
      have h1 := abs_selbergLam_le_one d z e₁ hd hz he₁
      have h2 := abs_selbergLam_le_one d z e₂ hd hz he₂
      have h3 := hcrt e₁ he₁ e₂ he₂
      set w := selbergLam d z e₁ * selbergLam d z e₂
      set c := ((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ)
      set m := (X : ℝ) / (((d * d : ℕ) * (Nat.lcm e₁ e₂ : ℕ) : ℝ))
      have hw : |w| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (selbergLam d z e₁), abs_nonneg (selbergLam d z e₂)]
      have hdiff : w * c - w * m ≤ 1 := by
        calc w * c - w * m = w * (c - m) := by ring
          _ ≤ |w * (c - m)| := le_abs_self _
          _ = |w| * |c - m| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul hw h3 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hm_eq : w * m = ((X : ℝ) / ((d : ℝ) ^ 2)) * (w / (Nat.lcm e₁ e₂ : ℝ)) := by
        simp only [m, Nat.cast_mul]; ring
      linarith
    calc ∑ e₁ ∈ D, ∑ e₂ ∈ D, selbergLam d z e₁ * selbergLam d z e₂ *
            ((A.filter (fun n => Nat.lcm e₁ e₂ ∣ n)).card : ℝ)
        ≤ ∑ e₁ ∈ D, ∑ e₂ ∈ D,
            (((X : ℝ) / ((d : ℝ) ^ 2)) *
              (selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ)) + 1) :=
          Finset.sum_le_sum fun e₁ he₁ => Finset.sum_le_sum fun e₂ he₂ => hterm_le e₁ he₁ e₂ he₂
      _ = ((X : ℝ) / ((d : ℝ) ^ 2)) *
            (∑ e₁ ∈ D, ∑ e₂ ∈ D, selbergLam d z e₁ * selbergLam d z e₂ / (Nat.lcm e₁ e₂ : ℝ)) +
            (D.card : ℝ) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
            mul_one]
          ring
      _ = (X : ℝ) / (((d : ℝ) ^ 2) * selbergS d z) + (D.card : ℝ) ^ 2 := by
          rw [selberg_diag d z hd.two_le hz]
          ring
      _ ≤ (X : ℝ) / (((d : ℝ) ^ 2) * selbergS d z) + (z : ℝ) ^ 2 := by
          have hDcard : D.card ≤ z := by
            calc D.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = z := by simp
          have hDcardR : (D.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hDcard
          nlinarith
  linarith

/-! ### Section 4: Assembly of `OMA.R_oeis_a298483_R1.H2` -/

private lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 2 * Real.sqrt u := by
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h := Real.log_le_sub_one_of_pos hsq_pos
  have hlog : Real.log u = 2 * Real.log (Real.sqrt u) := by
    have h1 : Real.log ((Real.sqrt u) ^ (2 : ℕ)) = (2 : ℕ) * Real.log (Real.sqrt u) :=
      Real.log_pow (Real.sqrt u) 2
    rw [Real.sq_sqrt hu.le] at h1
    simpa using h1
  linarith

private lemma four_log_succ_gt_log (X : ℕ) (hX : 1 ≤ X) :
    Real.log (X : ℝ) ≤ 4 * Real.log (((Nat.sqrt (Nat.sqrt X) : ℝ) + 1)) := by
  set Y := Nat.sqrt (Nat.sqrt X)
  have hlt1 : Nat.sqrt X < (Y + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt (Nat.sqrt X)
    nlinarith
  have hlt2 : X < (Y + 1) ^ 4 := by
    have h1 : Nat.sqrt X + 1 ≤ (Y + 1) ^ 2 := by omega
    have h2 : X < (Nat.sqrt X + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt X
      nlinarith
    have h3 : (Nat.sqrt X + 1) ^ 2 ≤ ((Y + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    nlinarith
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hleR : (X : ℝ) ≤ ((Y : ℝ) + 1) ^ 4 := by
    have : (X : ℝ) < ((Y + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hlt2
    push_cast at this
    exact this.le
  calc Real.log (X : ℝ) ≤ Real.log (((Y : ℝ) + 1) ^ 4) := Real.log_le_log hXR hleR
    _ = 4 * Real.log ((Y : ℝ) + 1) := by rw [Real.log_pow]; ring

private lemma bad_primes_upper (p B X : ℕ) (hp : p.Prime) (hB : 1 ≤ B) (hX : 16 ≤ X) :
    (((Finset.range (X + 1)).filter (fun q =>
      q.Prime ∧ ∃ d ∈ (p * q - 1).primeFactors, B < d ∧ d * d ∣ p * q - 1)).card : ℝ) ≤
      8 * (X : ℝ) / ((B : ℝ) * Real.log (X : ℝ)) +
        (Nat.sqrt (Nat.sqrt X) : ℝ) +
        (Nat.sqrt (Nat.sqrt X) : ℝ) ^ 3 +
        (X : ℝ) / (Nat.sqrt (Nat.sqrt X) : ℝ) +
        (Nat.sqrt (p * X) : ℝ) := by
  set Y := Nat.sqrt (Nat.sqrt X)
  have hY2 : 2 ≤ Y := by
    have h1 : 4 ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]; omega
    rw [Nat.le_sqrt]; omega
  have hY1 : 1 ≤ Y := by omega
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set S := (Finset.range (X + 1)).filter (fun q =>
    q.Prime ∧ ∃ d ∈ (p * q - 1).primeFactors, B < d ∧ d * d ∣ p * q - 1)
  set S_small := Finset.Icc 1 Y
  set S_med := ((Finset.Icc (B + 1) Y).filter Nat.Prime).biUnion (fun d =>
    (Finset.Icc 1 X).filter (fun q => q.Prime ∧ Y < q ∧ d * d ∣ p * q - 1))
  set S_large := ((Finset.Icc (Y + 1) (Nat.sqrt (p * X))).filter Nat.Prime).biUnion (fun d =>
    (Finset.Icc 1 X).filter (fun q => d * d ∣ p * q - 1))
  have hsub : S ⊆ S_small ∪ (S_med ∪ S_large) := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨hqX, hqp, d, hd_pf, hBd, hdd⟩
    have hq1 : 1 ≤ q := hqp.one_le
    have hq_le : q ≤ X := by omega
    by_cases hqY : q ≤ Y
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hq1, hqY⟩)
    · apply Finset.mem_union_right
      have hd_prime : d.Prime := Nat.prime_of_mem_primeFactors hd_pf
      have hd_le_sqrt : d ≤ Nat.sqrt (p * X) := by
        rw [Nat.le_sqrt]
        have hpos : 0 < p * q - 1 := by
          have : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hqp.two_le
          omega
        have h1 : d * d ≤ p * q - 1 := Nat.le_of_dvd hpos hdd
        have h2 : p * q ≤ p * X := Nat.mul_le_mul_left p hq_le
        omega
      by_cases hdY : d ≤ Y
      · apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hdY⟩, hd_prime⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hq_le⟩, hqp, by omega, hdd⟩⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hd_le_sqrt⟩, hd_prime⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hq_le⟩, hdd⟩⟩
  have hcard_union : (S.card : ℝ) ≤ (S_small.card : ℝ) + (S_med.card : ℝ) + (S_large.card : ℝ) := by
    have h1 : S.card ≤ S_small.card + (S_med.card + S_large.card) :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h1R : (S.card : ℝ) ≤ ((S_small.card + (S_med.card + S_large.card) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h1R
    linarith
  have hsmall_card : (S_small.card : ℝ) = (Y : ℝ) := by simp [S_small]
  -- Bound S_med via Selberg sieve
  have hmed_card : (S_med.card : ℝ) ≤
      8 * (X : ℝ) / ((B : ℝ) * Real.log (X : ℝ)) + (Y : ℝ) ^ 3 := by
    have hbu : (S_med.card : ℝ) ≤ ∑ d ∈ (Finset.Icc (B + 1) Y).filter Nat.Prime,
        (((Finset.Icc 1 X).filter (fun q => q.Prime ∧ Y < q ∧ d * d ∣ p * q - 1)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∀ d ∈ (Finset.Icc (B + 1) Y).filter Nat.Prime,
        (((Finset.Icc 1 X).filter (fun q => q.Prime ∧ Y < q ∧ d * d ∣ p * q - 1)).card : ℝ) ≤
          (8 * (X : ℝ) / Real.log (X : ℝ)) * (1 / ((d : ℝ) ^ 2)) + (Y : ℝ) ^ 2 := by
      intro d hd
      have hd_prime : d.Prime := (Finset.mem_filter.mp hd).2
      by_cases hdp : p = d
      · have hempty : (Finset.Icc 1 X).filter (fun q => q.Prime ∧ Y < q ∧ d * d ∣ p * q - 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q _ hq
          have hdvd1 : d ∣ p * q - 1 := (dvd_mul_left d d).trans hq.2.2
          have hdvd2 : d ∣ p * q := by rw [hdp]; exact dvd_mul_right d q
          have hpq1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hq.1.ne_zero)
          have h1 : d ∣ 1 := by
            have := Nat.dvd_sub hdvd2 hdvd1
            rwa [Nat.sub_sub_self hpq1] at this
          exact hd_prime.not_dvd_one h1
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hcop : p.Coprime (d * d) :=
          ((Nat.coprime_primes hp hd_prime).mpr hdp).mul_right
            ((Nat.coprime_primes hp hd_prime).mpr hdp)
        have hdd_gt : 1 < d * d := by nlinarith [hd_prime.two_le]
        obtain ⟨r₀, hr₀, hiff⟩ := exists_mod_of_dvd_mul_sub_one p (d * d) hp.pos hdd_gt hcop
        have hfeq : (Finset.Icc 1 X).filter (fun q => q.Prime ∧ Y < q ∧ d * d ∣ p * q - 1) =
            (Finset.Icc 1 X).filter (fun q => q.Prime ∧ Y < q ∧ q % (d * d) = r₀) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨hq, hpq, hYq, hdvd⟩ => ⟨hq, hpq, hYq, (hiff q hq.1).mp hdvd⟩,
            fun ⟨hq, hpq, hYq, hmod⟩ => ⟨hq, hpq, hYq, (hiff q hq.1).mpr hmod⟩⟩
        rw [hfeq]
        have hsieve := selberg_sieve_ap d Y X r₀ hd_prime hY1 hr₀
        have hS_ge : (1 / 8 : ℝ) * Real.log (X : ℝ) ≤ selbergS d Y := by
          have h1 := half_log_le_selbergS d Y hd_prime
          have h2 := four_log_succ_gt_log X (by omega)
          linarith
        have hS_pos : 0 < selbergS d Y := selbergS_pos hd_prime.two_le hY1
        have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by
          have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_prime.pos
          positivity
        have hdiv_le : (X : ℝ) / (((d : ℝ) ^ 2) * selbergS d Y) ≤
            (8 * (X : ℝ) / Real.log (X : ℝ)) * (1 / ((d : ℝ) ^ 2)) := by
          have hrhs : (8 * (X : ℝ) / Real.log (X : ℝ)) * (1 / ((d : ℝ) ^ 2)) =
              (X : ℝ) / (((d : ℝ) ^ 2) * ((1 / 8 : ℝ) * Real.log (X : ℝ))) := by
            field_simp [hlogX_pos.ne', hd2_pos.ne']
          rw [hrhs]
          exact div_le_div_of_nonneg_left (by positivity)
            (mul_pos hd2_pos (by positivity))
            (mul_le_mul_of_nonneg_left hS_ge hd2_pos.le)
        linarith
    calc (S_med.card : ℝ)
        ≤ ∑ d ∈ (Finset.Icc (B + 1) Y).filter Nat.Prime,
            ((8 * (X : ℝ) / Real.log (X : ℝ)) * (1 / ((d : ℝ) ^ 2)) + (Y : ℝ) ^ 2) :=
          hbu.trans (Finset.sum_le_sum hterm)
      _ = (8 * (X : ℝ) / Real.log (X : ℝ)) *
            (∑ d ∈ (Finset.Icc (B + 1) Y).filter Nat.Prime, (1 : ℝ) / ((d : ℝ) ^ 2)) +
            (((Finset.Icc (B + 1) Y).filter Nat.Prime).card : ℝ) * (Y : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * (X : ℝ) / Real.log (X : ℝ)) * (1 / (B : ℝ)) + (Y : ℝ) * (Y : ℝ) ^ 2 := by
          have hsum_d : ∑ d ∈ (Finset.Icc (B + 1) Y).filter Nat.Prime, (1 : ℝ) / ((d : ℝ) ^ 2) ≤
              1 / (B : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le B Y hB)
          have hcard_d : (((Finset.Icc (B + 1) Y).filter Nat.Prime).card : ℝ) ≤ (Y : ℝ) := by
            have h1 : ((Finset.Icc (B + 1) Y).filter Nat.Prime).card ≤ (Finset.Icc 1 Y).card :=
              Finset.card_le_card ((Finset.filter_subset _ _).trans (by
                intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega))
            simpa using (Nat.cast_le (α := ℝ)).mpr h1
          have h1 := mul_le_mul_of_nonneg_left hsum_d (show 0 ≤ 8 * (X : ℝ) / Real.log (X : ℝ) by positivity)
          have h2 := mul_le_mul_of_nonneg_right hcard_d (show 0 ≤ (Y : ℝ) ^ 2 by positivity)
          linarith
      _ = 8 * (X : ℝ) / ((B : ℝ) * Real.log (X : ℝ)) + (Y : ℝ) ^ 3 := by ring
  -- Bound S_large via trivial congruence bound
  have hlarge_card : (S_large.card : ℝ) ≤
      (X : ℝ) / (Y : ℝ) + (Nat.sqrt (p * X) : ℝ) := by
    have hbu : (S_large.card : ℝ) ≤ ∑ d ∈ (Finset.Icc (Y + 1) (Nat.sqrt (p * X))).filter Nat.Prime,
        (((Finset.Icc 1 X).filter (fun q => d * d ∣ p * q - 1)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hterm : ∀ d ∈ (Finset.Icc (Y + 1) (Nat.sqrt (p * X))).filter Nat.Prime,
        (((Finset.Icc 1 X).filter (fun q => d * d ∣ p * q - 1)).card : ℝ) ≤
          (X : ℝ) * (1 / ((d : ℝ) ^ 2)) + 1 := by
      intro d hd
      have hd_prime : d.Prime := (Finset.mem_filter.mp hd).2
      by_cases hdp : p = d
      · have hempty : (Finset.Icc 1 X).filter (fun q => d * d ∣ p * q - 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q hq hdvd
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hdvd1 : d ∣ p * q - 1 := (dvd_mul_left d d).trans hdvd
          have hdvd2 : d ∣ p * q := by rw [hdp]; exact dvd_mul_right d q
          have hpq1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by omega))
          have h1 : d ∣ 1 := by
            have := Nat.dvd_sub hdvd2 hdvd1
            rwa [Nat.sub_sub_self hpq1] at this
          exact hd_prime.not_dvd_one h1
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hcop : p.Coprime (d * d) :=
          ((Nat.coprime_primes hp hd_prime).mpr hdp).mul_right
            ((Nat.coprime_primes hp hd_prime).mpr hdp)
        have hdd_gt : 1 < d * d := by nlinarith [hd_prime.two_le]
        obtain ⟨r₀, hr₀, hiff⟩ := exists_mod_of_dvd_mul_sub_one p (d * d) hp.pos hdd_gt hcop
        have hfeq : (Finset.Icc 1 X).filter (fun q => d * d ∣ p * q - 1) =
            (Finset.Icc 1 X).filter (fun q => q % (d * d) = r₀) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨hq, hdvd⟩ => ⟨hq, (hiff q hq.1).mp hdvd⟩,
            fun ⟨hq, hmod⟩ => ⟨hq, (hiff q hq.1).mpr hmod⟩⟩
        rw [hfeq]
        have hbound := card_Icc_mod_le X (d * d) r₀ (by omega) hr₀
        have heq : (X : ℝ) / ((d * d : ℕ) : ℝ) = (X : ℝ) * (1 / ((d : ℝ) ^ 2)) := by
          rw [Nat.cast_mul]; ring
        linarith
    calc (S_large.card : ℝ)
        ≤ ∑ d ∈ (Finset.Icc (Y + 1) (Nat.sqrt (p * X))).filter Nat.Prime,
            ((X : ℝ) * (1 / ((d : ℝ) ^ 2)) + 1) :=
          hbu.trans (Finset.sum_le_sum hterm)
      _ = (X : ℝ) * (∑ d ∈ (Finset.Icc (Y + 1) (Nat.sqrt (p * X))).filter Nat.Prime,
            (1 : ℝ) / ((d : ℝ) ^ 2)) +
            (((Finset.Icc (Y + 1) (Nat.sqrt (p * X))).filter Nat.Prime).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (X : ℝ) * (1 / (Y : ℝ)) + (Nat.sqrt (p * X) : ℝ) := by
          have hsum_d : ∑ d ∈ (Finset.Icc (Y + 1) (Nat.sqrt (p * X))).filter Nat.Prime,
              (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / (Y : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le Y (Nat.sqrt (p * X)) hY1)
          have hcard_d : (((Finset.Icc (Y + 1) (Nat.sqrt (p * X))).filter Nat.Prime).card : ℝ) ≤
              (Nat.sqrt (p * X) : ℝ) := by
            have h1 : ((Finset.Icc (Y + 1) (Nat.sqrt (p * X))).filter Nat.Prime).card ≤
                (Finset.Icc 1 (Nat.sqrt (p * X))).card :=
              Finset.card_le_card ((Finset.filter_subset _ _).trans (by
                intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega))
            simpa using (Nat.cast_le (α := ℝ)).mpr h1
          have h1 := mul_le_mul_of_nonneg_left hsum_d (show (0 : ℝ) ≤ (X : ℝ) by positivity)
          linarith
      _ = (X : ℝ) / (Y : ℝ) + (Nat.sqrt (p * X) : ℝ) := by ring
  linarith

private lemma chebyshev_lower (X : ℕ) (hX : 1024 ≤ X) :
    (3 / 8 : ℝ) * (X : ℝ) ≤ (X.primeCounting : ℝ) * Real.log (X : ℝ) := by
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hcheb1 := Chebyshev.psi_ge X
  have hcheb2 := Chebyshev.psi_le_primeCounting_mul_log X
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogX1 : Real.log ((X : ℝ) + 1) ≤ (1 / 8 : ℝ) * (X : ℝ) := by
    have h1 : Real.log ((X : ℝ) + 1) ≤ 2 * Real.sqrt ((X : ℝ) + 1) :=
      log_le_two_sqrt (by positivity)
    have h2 : Real.sqrt ((X : ℝ) + 1) ≤ 2 * Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (2 * Real.sqrt (X : ℝ)) ^ 2 = 4 * (X : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hXR_pos.le]; ring
      rw [this]
      have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      linarith
    have h3 : (32 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hXR_pos.le]
      have hX_bigR : (1024 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have h4 : 4 * Real.sqrt (X : ℝ) ≤ (1 / 8 : ℝ) * (X : ℝ) := by
      have hsq : (Real.sqrt (X : ℝ)) ^ 2 = (X : ℝ) := Real.sq_sqrt hXR_pos.le
      have hsq_nonneg : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg (X : ℝ)
      nlinarith
    linarith
  have hmul : (1 / 2 : ℝ) * (X : ℝ) ≤ (X : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 hXR_pos.le |> fun h => by linarith
  linarith

private lemma final_bound (p C B M X : ℕ) (hp : p.Prime) (hC : 0 < C)
    (hB_ge_nat : 64 * C ≤ B) (hB1 : 1 ≤ B)
    (hM_ge_nat : 128 * C * (20 + 4 * p) ≤ M) (hM_128 : 128 ≤ M)
    (hX : (M ^ 2) ^ 4 ≤ X) :
    C * ((Finset.range (X + 1)).filter (fun q =>
      q.Prime ∧ ∃ d ∈ (p * q - 1).primeFactors, B < d ∧ d * d ∣ p * q - 1)).card <
      X.primeCounting := by
  set Y := Nat.sqrt (Nat.sqrt X)
  have hY_ge : M ^ 2 ≤ Y := by
    have h1 : (M ^ 2) ^ 2 ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]
      have : ((M ^ 2) ^ 2) * ((M ^ 2) ^ 2) = (M ^ 2) ^ 4 := by ring
      omega
    rw [Nat.le_sqrt]
    nlinarith
  have hY_pos : 1 ≤ Y := by nlinarith
  have hX16 : 16 ≤ X := by
    have hM2 : 2 ≤ M := by omega
    have h2 : 16 ≤ (M ^ 2) ^ 4 := by
      calc 16 = (2 ^ 2) ^ 2 := by decide
        _ ≤ (M ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hM2 2) 2
        _ ≤ (M ^ 2) ^ 4 := Nat.pow_le_pow_right (by nlinarith) (by omega)
    omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hY4_le_X_nat : Y ^ 4 ≤ X := by
    have h1 : Y ^ 2 ≤ Nat.sqrt X := by
      have := Nat.sqrt_le (Nat.sqrt X)
      nlinarith
    have := Nat.sqrt_le X
    nlinarith
  have hY4_le_X : (Y : ℝ) ^ 4 ≤ (X : ℝ) := by exact_mod_cast hY4_le_X_nat
  have hX_le_16Y4_nat : X ≤ 16 * Y ^ 4 := by
    have h1 : Nat.sqrt X < (Y + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt (Nat.sqrt X)
      nlinarith
    have h2 : X < (Y + 1) ^ 4 := by
      have h1' : Nat.sqrt X + 1 ≤ (Y + 1) ^ 2 := by omega
      have h2' : X < (Nat.sqrt X + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt X
        nlinarith
      have h3 : (Nat.sqrt X + 1) ^ 2 ≤ ((Y + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1' 2
      nlinarith
    have h3 : Y + 1 ≤ 2 * Y := by omega
    have hpow : (Y + 1) ^ 4 ≤ (2 * Y) ^ 4 := Nat.pow_le_pow_left h3 4
    have h4 : (2 * Y) ^ 4 = 16 * Y ^ 4 := by ring
    omega
  have hX_lt_16Y4 : (X : ℝ) ≤ 16 * (Y : ℝ) ^ 4 := by exact_mod_cast hX_le_16Y4_nat
  have hYR_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_pos
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_le : Real.log (X : ℝ) ≤ 12 * Real.sqrt (Y : ℝ) := by
    have h1 : Real.log (X : ℝ) ≤ Real.log (16 * (Y : ℝ) ^ 4) :=
      Real.log_le_log hXR_pos hX_lt_16Y4
    have h2 : Real.log (16 * (Y : ℝ) ^ 4) = 4 * Real.log (2 * (Y : ℝ)) := by
      have : 16 * (Y : ℝ) ^ 4 = (2 * (Y : ℝ)) ^ (4 : ℕ) := by ring
      rw [this, Real.log_pow]
      norm_num
    have h3 : Real.log (2 * (Y : ℝ)) ≤ 2 * Real.sqrt (2 * (Y : ℝ)) :=
      log_le_two_sqrt (by positivity)
    have h4 : Real.sqrt (2 * (Y : ℝ)) ≤ (3 / 2 : ℝ) * Real.sqrt (Y : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (Y : ℝ)]
    linarith
  have hsqrt_pX : (Nat.sqrt (p * X) : ℝ) ≤ 4 * (p : ℝ) * (Y : ℝ) ^ 3 := by
    have h1 : p * X ≤ (4 * p * Y ^ 3) ^ 2 := by
      have hp1 : 1 ≤ p := hp.one_le
      have hY2_le : Y ^ 4 ≤ Y ^ 6 := by
        calc Y ^ 4 = Y ^ 4 * 1 := (mul_one _).symm
          _ ≤ Y ^ 4 * Y ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
          _ = Y ^ 6 := by ring
      have hp_le : p ≤ p ^ 2 := by nlinarith
      calc p * X ≤ p * (16 * Y ^ 4) := Nat.mul_le_mul_left p hX_le_16Y4_nat
        _ ≤ p ^ 2 * (16 * Y ^ 6) := Nat.mul_le_mul hp_le (Nat.mul_le_mul_left 16 hY2_le)
        _ = (4 * p * Y ^ 3) ^ 2 := by ring
    have h2 : Nat.sqrt (p * X) ≤ 4 * p * Y ^ 3 := by
      by_contra hlt
      have hge : 4 * p * Y ^ 3 + 1 ≤ Nat.sqrt (p * X) := by omega
      have hsq : (4 * p * Y ^ 3 + 1) * (4 * p * Y ^ 3 + 1) ≤ p * X := Nat.le_sqrt.mp hge
      nlinarith
    exact_mod_cast h2
  set bad := ((Finset.range (X + 1)).filter (fun q =>
    q.Prime ∧ ∃ d ∈ (p * q - 1).primeFactors, B < d ∧ d * d ∣ p * q - 1)).card
  have hbad := bad_primes_upper p B X hp hB1 hX16
  have hXdivY : (X : ℝ) / (Y : ℝ) ≤ 16 * (Y : ℝ) ^ 3 := by
    rw [div_le_iff₀ hYR_pos]
    nlinarith [hX_lt_16Y4]
  have hY_le_Y3 : (Y : ℝ) ≤ (Y : ℝ) ^ 3 := by
    have hY1R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_pos
    have hY2R : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbad' : (bad : ℝ) ≤
      8 * (X : ℝ) / ((B : ℝ) * Real.log (X : ℝ)) + (20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3 := by
    linarith
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hB_ge : 64 * (C : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge_nat
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have hmain_term : (C : ℝ) * (8 * (X : ℝ) / ((B : ℝ) * Real.log (X : ℝ))) * Real.log (X : ℝ) ≤
      (1 / 8 : ℝ) * (X : ℝ) := by
    have hsimp : (C : ℝ) * (8 * (X : ℝ) / ((B : ℝ) * Real.log (X : ℝ))) * Real.log (X : ℝ) =
        (8 * (C : ℝ) / (B : ℝ)) * (X : ℝ) := by
      field_simp [hBpos.ne', hlogX_pos.ne']
    rw [hsimp]
    have hfrac : 8 * (C : ℝ) / (B : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hBpos]
      linarith
    nlinarith
  have hsqrtY_ge : (M : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (by positivity) hYR_pos.le]
    exact_mod_cast hY_ge
  have herr_term : (C : ℝ) * ((20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3) * Real.log (X : ℝ) ≤
      (1 / 8 : ℝ) * (X : ℝ) := by
    have hM_bound : 128 * (C : ℝ) * (20 + 4 * (p : ℝ)) ≤ (M : ℝ) := by exact_mod_cast hM_ge_nat
    have h1 : (C : ℝ) * ((20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3) * Real.log (X : ℝ) ≤
        12 * (C : ℝ) * (20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3 * Real.sqrt (Y : ℝ) := by
      have hpos : 0 ≤ (C : ℝ) * ((20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3) := by positivity
      have := mul_le_mul_of_nonneg_left hlogX_le hpos
      linarith
    have h2 : 12 * (C : ℝ) * (20 + 4 * (p : ℝ)) * Real.sqrt (Y : ℝ) ≤ (1 / 8 : ℝ) * (Y : ℝ) := by
      have hsq : (Real.sqrt (Y : ℝ)) ^ 2 = (Y : ℝ) := Real.sq_sqrt hYR_pos.le
      have hcoeff : 96 * (C : ℝ) * (20 + 4 * (p : ℝ)) ≤ Real.sqrt (Y : ℝ) := by linarith
      nlinarith [Real.sqrt_nonneg (Y : ℝ)]
    have hY3_nonneg : (0 : ℝ) ≤ (Y : ℝ) ^ 3 := by positivity
    have h3 : 12 * (C : ℝ) * (20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3 * Real.sqrt (Y : ℝ) ≤
        (1 / 8 : ℝ) * (Y : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left h2 hY3_nonneg
      linarith
    linarith
  have hlhs_le : ((C * bad : ℕ) : ℝ) * Real.log (X : ℝ) ≤ (1 / 4 : ℝ) * (X : ℝ) := by
    rw [Nat.cast_mul]
    have h1 : (C : ℝ) * (bad : ℝ) * Real.log (X : ℝ) ≤
        (C : ℝ) * (8 * (X : ℝ) / ((B : ℝ) * Real.log (X : ℝ)) +
          (20 + 4 * (p : ℝ)) * (Y : ℝ) ^ 3) * Real.log (X : ℝ) := by
      have := mul_le_mul_of_nonneg_left hbad' hCpos.le
      exact mul_le_mul_of_nonneg_right this hlogX_pos.le
    linarith
  have hX_big : 1024 ≤ X := by
    have hY128 : 128 ≤ Y :=
      calc 128 ≤ 128 ^ 2 := by decide
        _ ≤ M ^ 2 := Nat.pow_le_pow_left hM_128 2
        _ ≤ Y := hY_ge
    calc 1024 ≤ 128 ^ 4 := by decide
      _ ≤ Y ^ 4 := Nat.pow_le_pow_left hY128 4
      _ ≤ X := hY4_le_X_nat
  have hrhs_ge : (3 / 8 : ℝ) * (X : ℝ) ≤ (X.primeCounting : ℝ) * Real.log (X : ℝ) :=
    chebyshev_lower X hX_big
  have hstrict : ((C * bad : ℕ) : ℝ) * Real.log (X : ℝ) < (X.primeCounting : ℝ) * Real.log (X : ℝ) :=
    lt_of_le_of_lt hlhs_le (lt_of_lt_of_le (by linarith : (1 / 4 : ℝ) * (X : ℝ) < (3 / 8 : ℝ) * (X : ℝ)) hrhs_ge)
  have hstrict' : ((C * bad : ℕ) : ℝ) < (X.primeCounting : ℝ) :=
    lt_of_mul_lt_mul_right hstrict hlogX_pos.le
  exact_mod_cast hstrict'

end OEISA298483H2

theorem OMA.solution : OMA.R_oeis_a298483_R1.H2 := by
  intro p hp C hC
  refine ⟨64 * C + 1, ((128 * C * (20 + 4 * p) + 128) ^ 2) ^ 4, fun X hX => ?_⟩
  exact OEISA298483H2.final_bound p C (64 * C + 1) (128 * C * (20 + 4 * p) + 128) X
    hp hC (by omega) (by omega) (by omega) (by omega) hX
