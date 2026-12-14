import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R2

-- Step Erdos396.erdos_396.R4.H2.R5.H3.R2.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R4.H2.R5.H3.R2.H2.R2
-- H2 := for B >= k+2 and large T, B times the number of t < T such that some n - i (n = (t+1)A - 1, i <= k)
-- has a repeated prime factor p > k+1 is at most 2(k+1)T.
-- Proof: such p does not divide A (else p | i+1 <= k+1 < p), so p > B (p <= B would divide B! | A); square sieve:
-- for fixed (i, p) at most T/p^2 + 1 values of t+1, p <= sqrt(TA), and sum T/p^2 over p > B is at most T/B.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R3.H1.lean (via LTS Wiki)
-- (the lemmas sum_inv_sq_le and sum_div_sq_le are copied from that file)

open scoped Classical BigOperators

namespace OMA.Y0E396a

lemma sum_inv_sq_le (B d : ℕ) (hB : 0 < B) :
    ∑ j ∈ Finset.range d, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) ≤ (1 : ℚ) / (B : ℚ) := by
  have htel : ∀ k : ℕ,
      ∑ j ∈ Finset.range k,
        ((1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ)) =
        (1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((B + k : ℕ) : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((B + (k + 1) : ℕ) : ℚ) = ((B + k + 1 : ℕ) : ℚ) := by
        push_cast; ring
      rw [hcast]
      ring
  have hstep : ∀ j ∈ Finset.range d,
      (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2 ≤
        (1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) := by
    intro j _
    have ha : (0 : ℚ) < ((B + j : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < B + j)
    have hb : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < B + j + 1)
    have hdiff : ((B + j + 1 : ℕ) : ℚ) - ((B + j : ℕ) : ℚ) = 1 := by push_cast; ring
    have hle : ((B + j : ℕ) : ℚ) ≤ ((B + j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : B + j ≤ B + j + 1)
    rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, hdiff]
    exact one_div_le_one_div_of_le (mul_pos ha hb) (by nlinarith)
  calc ∑ j ∈ Finset.range d, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2)
      ≤ ∑ j ∈ Finset.range d,
          ((1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ)) :=
        Finset.sum_le_sum hstep
    _ = (1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((B + d : ℕ) : ℚ) := htel d
    _ ≤ (1 : ℚ) / (B : ℚ) := by
        have hpos : (0 : ℚ) ≤ (1 : ℚ) / ((B + d : ℕ) : ℚ) := by positivity
        linarith

lemma sum_div_sq_le (T B S : ℕ) (hB : 0 < B) :
    ∑ k ∈ Finset.Ioc B S, T / k ^ 2 ≤ T / B := by
  by_cases hBS : S ≤ B
  · have hE : Finset.Ioc B S = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hE, Finset.sum_empty]
    exact Nat.zero_le _
  · have hBS' : B < S := by omega
    let d := S - B
    have hbij : ∑ k ∈ Finset.Ioc B S, T / k ^ 2 =
        ∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2 := by
      refine Finset.sum_nbij (fun k => k - B - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ioc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_coe, Finset.mem_Ioc] at hk₁ hk₂
        dsimp only at heq
        omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨B + j + 1, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_Ioc]; omega
        · dsimp only; omega
      · intro k hk
        rw [Finset.mem_Ioc] at hk
        congr 1
        have : B + (k - B - 1) + 1 = k := by omega
        rw [this]
    have hq_le : ((∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2 : ℕ) : ℚ) ≤
        (T : ℚ) / (B : ℚ) := by
      calc ((∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2 : ℕ) : ℚ)
          = ∑ j ∈ Finset.range d, ((T / (B + j + 1) ^ 2 : ℕ) : ℚ) := by push_cast; rfl
        _ ≤ ∑ j ∈ Finset.range d, (T : ℚ) * ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [mul_one_div]
            have hden : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) ^ 2 := by
              have : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < B + j + 1)
              positivity
            rw [le_div_iff₀ hden]
            have hnat : (T / (B + j + 1) ^ 2) * (B + j + 1) ^ 2 ≤ T :=
              Nat.div_mul_le_self T ((B + j + 1) ^ 2)
            exact_mod_cast hnat
        _ = (T : ℚ) * ∑ j ∈ Finset.range d, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (T : ℚ) * ((1 : ℚ) / (B : ℚ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le B d hB) (Nat.cast_nonneg T)
        _ = (T : ℚ) / (B : ℚ) := by ring
    have hB_pos_q : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
    have hmul_q : (((∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2) * B : ℕ) : ℚ) ≤ (T : ℚ) := by
      rw [Nat.cast_mul]
      exact (le_div_iff₀ hB_pos_q).mp hq_le
    have hmul_nat : (∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2) * B ≤ T := by
      exact_mod_cast hmul_q
    rw [hbij]
    exact (Nat.le_div_iff_mul_le hB).mpr hmul_nat

lemma card_sq_dvd_le' (X A q i k : ℕ) (hq : q.Prime) (hqi : i + 1 < q) :
    ((Finset.Icc 1 X).filter (fun m => k + 1 < m * A ∧ i + 1 ≤ m * A ∧ q ^ 2 ∣ m * A - 1 - i)).card
      ≤ X / q ^ 2 + 1 := by
  by_cases hqA : q ∣ A
  · have : ((Finset.Icc 1 X).filter
        (fun m => k + 1 < m * A ∧ i + 1 ≤ m * A ∧ q ^ 2 ∣ m * A - 1 - i)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro m _ ⟨_, hle, hd⟩
      have h1 : q ∣ m * A - 1 - i := (dvd_pow_self q (by norm_num)).trans hd
      have h2 : q ∣ m * A := dvd_mul_of_dvd_right hqA m
      have h3 : q ∣ m * A - (m * A - 1 - i) := Nat.dvd_sub h2 h1
      have e : m * A - (m * A - 1 - i) = i + 1 := by omega
      rw [e] at h3
      have := Nat.le_of_dvd (by omega) h3
      omega
    rw [this, Finset.card_empty]
    exact Nat.zero_le _
  · have hcop : Nat.gcd (q ^ 2) A = 1 :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA)
    have hq2 : 0 < q ^ 2 := pow_pos hq.pos 2
    rw [← Finset.card_range (X / q ^ 2 + 1)]
    refine Finset.card_le_card_of_injOn (fun m => m / q ^ 2) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2)
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      have hd1 : q ^ 2 ∣ m₁ * A - (i + 1) := by
        have : m₁ * A - 1 - i = m₁ * A - (i + 1) := by omega
        exact this ▸ hm₁.2.2.2
      have hd2 : q ^ 2 ∣ m₂ * A - (i + 1) := by
        have : m₂ * A - 1 - i = m₂ * A - (i + 1) := by omega
        exact this ▸ hm₂.2.2.2
      have e1 : A * m₁ ≡ i + 1 [MOD q ^ 2] := by
        rw [mul_comm]; exact ((Nat.modEq_iff_dvd' hm₁.2.2.1).mpr hd1).symm
      have e2 : A * m₂ ≡ i + 1 [MOD q ^ 2] := by
        rw [mul_comm]; exact ((Nat.modEq_iff_dvd' hm₂.2.2.1).mpr hd2).symm
      have hmm : m₁ ≡ m₂ [MOD q ^ 2] := Nat.ModEq.cancel_left_of_coprime hcop (e1.trans e2.symm)
      dsimp only at heq
      rw [← Nat.div_add_mod m₁ (q ^ 2), ← Nat.div_add_mod m₂ (q ^ 2), heq, hmm]

lemma sieve (A k T : ℕ) (hA : 0 < A) (hT : k + 2 ≤ T) :
    ∃ L : ℕ, ∀ X ≥ L, ∃ B : Finset ℕ, B.card ≤ 2 * (k + 1) * X / T ∧
      ∀ m ∈ Finset.Icc 1 X, ∀ i ≤ k, ∀ p : ℕ,
        p.Prime → T < p → p ^ 2 ∣ m * A - 1 - i → m ∈ B := by
  refine ⟨4 * T ^ 2 * A + 4 * T + 1, ?_⟩
  intro X hX
  set S := Nat.sqrt (X * A) with hS
  set P := (Finset.Ioc T S).filter Nat.Prime with hP
  set Big := (Finset.range (k + 1)).biUnion (fun i => P.biUnion (fun q =>
    (Finset.Icc 1 X).filter (fun m => k + 1 < m * A ∧ i + 1 ≤ m * A ∧ q ^ 2 ∣ m * A - 1 - i))) with hBig
  refine ⟨Finset.Icc 1 (k + 1) ∪ Big, ?_, ?_⟩
  · -- size
    have hT0 : 0 < T := by omega
    have hbig : Big.card ≤ (k + 1) * (X / T + S) := by
      refine (Finset.card_biUnion_le).trans ?_
      have hi : ∀ i ∈ Finset.range (k + 1), (P.biUnion (fun q =>
          (Finset.Icc 1 X).filter (fun m => k + 1 < m * A ∧ i + 1 ≤ m * A ∧ q ^ 2 ∣ m * A - 1 - i))).card
          ≤ X / T + S := by
        intro i hi
        have hik : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ q ∈ P, ((Finset.Icc 1 X).filter
              (fun m => k + 1 < m * A ∧ i + 1 ≤ m * A ∧ q ^ 2 ∣ m * A - 1 - i)).card
            ≤ ∑ q ∈ P, (X / q ^ 2 + 1) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hq' := Finset.mem_filter.mp hq
              have hqT := (Finset.mem_Ioc.mp hq'.1).1
              exact card_sq_dvd_le' X A q i k hq'.2 (by omega)
          _ ≤ ∑ q ∈ Finset.Ioc T S, (X / q ^ 2 + 1) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = ∑ q ∈ Finset.Ioc T S, X / q ^ 2 + (Finset.Ioc T S).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ X / T + S := by
              have h1 := sum_div_sq_le X T S hT0
              have h2 : (Finset.Ioc T S).card ≤ S := by
                rw [Nat.card_Ioc]; omega
              omega
      calc ∑ i ∈ Finset.range (k + 1), (P.biUnion (fun q =>
            (Finset.Icc 1 X).filter (fun m => k + 1 < m * A ∧ i + 1 ≤ m * A ∧ q ^ 2 ∣ m * A - 1 - i))).card
          ≤ ∑ i ∈ Finset.range (k + 1), (X / T + S) := Finset.sum_le_sum hi
        _ = (k + 1) * (X / T + S) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hunion : (Finset.Icc 1 (k + 1) ∪ Big).card ≤ (k + 1) + (k + 1) * (X / T + S) := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    -- S + 1 <= X / T
    have hs := Nat.sqrt_le (X * A)
    have hTS : T * (S + 1) ≤ X := by
      have h2 : 2 * (T * S) ≤ X := by
        have hsq : (2 * (T * S)) * (2 * (T * S)) ≤ X * X := by
          have c1 : (2 * (T * S)) * (2 * (T * S)) = 4 * T ^ 2 * (S * S) := by ring
          rw [c1]
          have hXA : 4 * T ^ 2 * A ≤ X := by omega
          calc 4 * T ^ 2 * (S * S) ≤ 4 * T ^ 2 * (X * A) := Nat.mul_le_mul_left _ hs
            _ = (4 * T ^ 2 * A) * X := by ring
            _ ≤ X * X := Nat.mul_le_mul_right _ hXA
        exact Nat.mul_self_le_mul_self_iff.mp hsq
      have h3 : 2 * T ≤ X := by omega
      have e : T * (S + 1) = T * S + T := by ring
      rw [e]
      omega
    have hS1 : S + 1 ≤ X / T := (Nat.le_div_iff_mul_le hT0).mpr (by rw [mul_comm]; exact hTS)
    have hdiv : 2 * (k + 1) * (X / T) ≤ 2 * (k + 1) * X / T := Nat.mul_div_le_mul_div_assoc _ _ _
    have hfin : (k + 1) + (k + 1) * (X / T + S) ≤ 2 * (k + 1) * (X / T) := by
      have e1 : (k + 1) + (k + 1) * (X / T + S) = (k + 1) * (X / T) + (k + 1) * (S + 1) := by ring
      have e2 : 2 * (k + 1) * (X / T) = (k + 1) * (X / T) + (k + 1) * (X / T) := by ring
      rw [e1, e2]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hS1) _
    omega
  · -- membership
    intro m hm i hi p hp hTp hpd
    have hm' := Finset.mem_Icc.mp hm
    rw [Finset.mem_union]
    by_cases hsmall : m * A ≤ k + 1
    · left
      have : m ≤ m * A := Nat.le_mul_of_pos_right m hA
      exact Finset.mem_Icc.mpr ⟨hm'.1, by omega⟩
    · right
      push_neg at hsmall
      rw [hBig, Finset.mem_biUnion]
      refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨p, ?_, ?_⟩
      · rw [hP, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨hTp, ?_⟩, hp⟩
        have hpos : 0 < m * A - 1 - i := by omega
        have hle : p ^ 2 ≤ m * A - 1 - i := Nat.le_of_dvd hpos hpd
        have hmX : m * A ≤ X * A := Nat.mul_le_mul_right A hm'.2
        apply Nat.le_sqrt.mpr
        have h1 : m * A - 1 - i ≤ m * A := by omega
        calc p * p = p ^ 2 := by ring
          _ ≤ X * A := hle.trans (h1.trans hmX)
      · exact Finset.mem_filter.mpr ⟨hm, hsmall, by omega, hpd⟩

end OMA.Y0E396a

open OMA.Y0E396a in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2_H2_R2.H2 := by
  intro k B hB
  have hA : 0 < B.factorial * (k + 2).factorial ^ (k + 1) :=
    Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.factorial_pos _) _)
  obtain ⟨L, hL⟩ := sieve (B.factorial * (k + 2).factorial ^ (k + 1)) k B hA hB
  refine ⟨L, fun T hT => ?_⟩
  obtain ⟨F, hFc, hF⟩ := hL T hT
  intro A
  have hAk : k + 2 ≤ A := by
    have h1 : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial _
    have h2 : (k + 2).factorial ≤ (k + 2).factorial ^ (k + 1) :=
      Nat.le_self_pow (by omega) _
    have h3 : (k + 2).factorial ^ (k + 1) ≤ A :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    omega
  have hsub : ((Finset.range T).filter fun t =>
      let n := (t + 1) * A - 1
      ∃ i ≤ k, ∃ p ∈ (n - i).primeFactors, k + 1 < p ∧
        1 < (n - i).factorization p).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun t => t + 1) ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at ht
      obtain ⟨htT, i, hi, p, hpf, hpk, hfac⟩ := ht
      obtain ⟨hp, hpd, hn0⟩ := Nat.mem_primeFactors.mp hpf
      have hsq : p ^ 2 ∣ (t + 1) * A - 1 - i :=
        (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
      have hBp : B < p := by
        by_contra hle
        push Not at hle
        have h1 : p ∣ A := Dvd.dvd.mul_right (Nat.dvd_factorial hp.pos hle) _
        have h2 : p ∣ (t + 1) * A := Dvd.dvd.mul_left h1 _
        have hge : A ≤ (t + 1) * A := Nat.le_mul_of_pos_left _ (by omega)
        have h3 : p ∣ (t + 1) * A - ((t + 1) * A - 1 - i) := Nat.dvd_sub h2 hpd
        have e : (t + 1) * A - ((t + 1) * A - 1 - i) = i + 1 := by omega
        rw [e] at h3
        have := Nat.le_of_dvd (by omega) h3
        omega
      exact hF (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) i hi p hp hBp hsq
    · intro a _ b _ h
      simp only at h
      omega
  have hB0 : 0 < B := by omega
  calc B * _ ≤ B * F.card := Nat.mul_le_mul_left _ hsub
    _ ≤ B * (2 * (k + 1) * T / B) := Nat.mul_le_mul_left _ hFc
    _ ≤ 2 * (k + 1) * T := Nat.mul_div_le _ _
