import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1

/-
Write a for the exponent of 2 and σ for the sum of reciprocals of repeated
odd primes. For a ≥ 10 the path method of Graham, as formalized in the
ancestors, gives bounds for σ independent of the number of primes.

* H1 has q ≥ 23 and σ > 1/60. H2 has q = 11 and σ > 1/210.
* H3 has q = 5 and σ > 1/300, with stronger bounds if certain small primes
  are absent or repeated.
* H4 is the remaining q = 5 case. Here 16 divides a, 7 occurs exactly once,
  and at least one of 13, 19, 31 occurs exactly once, with exclusions below.

The key estimate is smooth_loss. If σ ≤ δ < 1/3, the reciprocal sum of
nontrivial odd parts supported on the repeated primes is at most δ/(1-δ).
Grouping leaves by their odd part then costs at most (1-δ)/(1-3δ).
The path starting at 3 and the paths starting at 7, 31 and 127 are bounded
separately by testing the possible predecessors modulo 6 times the child.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H2.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H2.R1.H1
-- Credit: @Eloitor

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open Finset

-- The next three lemmas and parts of the kernel calculation in pressure
-- are from Erdos1052C7 and RepeatedSupport17.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R1.H3.R1.lean#L159-L393 (via LTS Wiki)
theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0


-- Combine local losses before multiplying. This keeps the estimate independent
-- of the number of repeated primes.
lemma loss_product (T : Finset ℕ) (c : ℚ) (hc : 0 ≤ c)
    (ht : ∀ t ∈ T, c < (t : ℚ)) :
    (1 - ∑ t ∈ T, c / (t : ℚ)) * ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - c)) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have h := ht a (mem_insert_self _ _)
    have hT := fun t (ht' : t ∈ T) => ht t (mem_insert_of_mem ht')
    have hP : 0 ≤ ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - c)) :=
      prod_nonneg fun t ht' => div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hT t ht').le)
    have hS : 0 ≤ ∑ t ∈ T, c / (t : ℚ) := sum_nonneg fun _ _ => by positivity
    rw [sum_insert ha, prod_insert ha, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hP) (ih hT)
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < (a : ℚ) - c)]
    have he := div_mul_cancel₀ c (by linarith : (a : ℚ) ≠ 0)
    nlinarith [mul_nonneg hS hc]

lemma smooth_loss (N U : Finset ℕ) (hN : ∀ z ∈ N, z.Prime)
    (hu : ∀ u ∈ U, 3 ≤ u ∧ (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N))
    {δ : ℚ} (_hd : 0 ≤ δ) (hd' : δ < 1 / 3)
    (hs : ∑ z ∈ N, (1 : ℚ) / z ≤ δ) :
    ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 2)) ≤ (1 - δ) / (1 - 3 * δ) := by
  have he := smooth_recip N hN (insert 1 U) (by
    intro u h
    rcases mem_insert.mp h with rfl | h
    · exact ⟨by decide, fun r hr h1 => (hr.not_dvd_one h1).elim⟩
    · exact ⟨(hu _ h).2.1, (hu _ h).2.2.2⟩)
  rw [sum_insert (fun h => (hu 1 h).2.2.1 rfl), Nat.cast_one, div_one] at he
  have hN' := loss_product N 1 (by norm_num) (fun z hz => by exact_mod_cast (hN z hz).one_lt)
  have he' := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1 - δ)
  have hp : 0 ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
    refine prod_nonneg fun z hz => div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
    exact_mod_cast (hN z hz).one_lt.le
  have b := he'.trans ((mul_le_mul_of_nonneg_right (sub_le_sub_left hs 1) hp).trans hN')
  have hl := loss_product U 2 (by norm_num) (fun u hu' => by exact_mod_cast (show 2 < u from (hu _ hu').1))
  have hs2 : (∑ u ∈ U, (2 : ℚ) / u) = 2 * ∑ u ∈ U, (1 : ℚ) / u := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [hs2] at hl
  have hu0 : 0 ≤ ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 2)) := by
    refine prod_nonneg fun u h => div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
    exact_mod_cast (show 2 ≤ u by have := (hu u h).1; omega)
  rw [le_div_iff₀ (by linarith : 0 < 1 - 3*δ), mul_comm]
  have hb : 1 - 3*δ ≤ (1-δ)*(1-2*∑ u ∈ U, (1 : ℚ) / u) := by linarith
  refine le_trans (mul_le_mul_of_nonneg_right hb hu0) ?_
  · rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1-δ)

-- Group by odd part as in the ancestor nleaf_bound.
lemma sparse_leaf {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime) (L : Finset ℕ)
    {δ : ℚ} (hd : 0 ≤ δ) (hd' : δ < 1 / 3)
    (hs : ∑ z ∈ N, (1 : ℚ) / z ≤ δ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (1-δ)/(1-3*δ) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have h3 : ∀ u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2), 3 ≤ u ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    refine ⟨by omega, h0, hne1, fun r hr hrd => ?_⟩
    exact hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
  refine (Finset.prod_le_prod (g := fun u : ℕ => (u : ℚ) / ((u : ℚ) - 2))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber_bound (h3 u hu').1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨_, hk, by rw [← hqu]; exact he⟩)
  · exact smooth_loss N _ hN h3 hd hd' hs

lemma square_loss {S : Finset ℕ} {δ : ℚ} (hd : 0 ≤ δ) (hd' : δ < 1 / 3)
    (hs : ∑ z ∈ S, (1 : ℚ) / z ≤ δ) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ 2) ≤ 1 / (1 - δ ^ 2) := by
  have h : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 ≤ δ ^ 2 := by
    calc
      _ ≤ ∑ p ∈ S, δ * (1 / (p : ℚ)) := by
        apply sum_le_sum
        intro p hp
        have h1 := (single_le_sum (f := fun z : ℕ => (1 : ℚ) / z)
          (fun _ _ => by positivity) hp).trans hs
        simpa only [← sq, one_div_pow] using
          mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (p : ℚ))
      _ ≤ _ := by rw [← mul_sum, sq]; exact mul_le_mul_of_nonneg_left hs hd
  rw [le_div_iff₀ (by nlinarith : 0 < 1 - δ^2), mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) (by positivity)).trans
    (one_sub_sum_mul_prod_le S (fun p => 1 / (p : ℚ)^2) (fun _ _ => by positivity))

-- Apply the ancestor path inequality. Only the four small Mersenne primes
-- need individual weights. The other leaves are controlled by sparse_leaf.
set_option maxHeartbeats 800000 in
theorem pressure {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (ha : 10 ≤ padicValNat 2 n)
    (h3 : 3 ∉ S) {δ : ℚ} (hd : 0 ≤ δ) (hd' : δ < 1 / 3)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      ∀ c ∈ n.primeFactors, c ≠ 2 → n.factorization c = 1 → c ∣ p + 1 →
        (3 ∣ p + 1 → c ≤ 3) →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hfin : 1025 / 1024 * (1 / (1 - δ ^ 2)) *
       ((1-δ)/(1-3*δ) * (β 3 * β 7 * β 31 * β 127 * (2048/2047))) < 2) :
    δ < ∑ z ∈ S, (1 : ℚ) / z := by
  by_contra! hsmall
  have hn0 := hn.2.ne'
  have hm : 10 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp hp2 hps
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h => hps ((hS p).2 ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).2 h⟩)
    omega
  have E := kernel_balance hn h2 hs
  have hfilter : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
    ext p
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      obtain ⟨hp, hp2, hsq⟩ := (hS p).1 h
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq, hn0⟩⟩, h⟩
  rw [hfilter] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have he := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase he), Finset.ne_of_mem_erase he⟩
  have hK : ∀ r : ℕ, r.Prime → r ∣ ∏ z ∈ S, z ^ n.factorization z → r ∈ S := by
    intro r hr hd
    obtain ⟨p, hp, hpow⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hr ((hS p).1 hp).1).mp (hr.dvd_of_dvd_pow hpow)]
  have hKpos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
    Finset.prod_pos fun p hp => pow_pos ((hS p).1 hp).1.pos _
  have simple (p : ℕ) (hp : p ∈ P) : n.factorization p = 1 := by
    obtain ⟨h, hs'⟩ := Finset.mem_filter.mp hp
    exact hs p (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h) hs'
  have pf (p : ℕ) (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have hb (p : ℕ) (hp : p ∈ P) := hB p (pf _ hp) (hP p hp).2 (simple _ hp)
  obtain ⟨L, hLP, hleaf, hineq⟩ := master_gen hP hK hKpos E β hb (by
    intro p hp c hc dv hmin
    exact h4 p (pf _ hp) (hP _ hp).2 (simple _ hp) c (pf _ hc) (hP _ hc).2 (simple _ hc)
      dv (hmin 3 Nat.prime_three (by decide) h3))
  have hratio : ((∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
      (∏ p ∈ S, p ^ n.factorization p : ℕ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ 2) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_le_prod (fun p _ => by positivity)
    intro p hp
    obtain ⟨hpp, _, hsq⟩ := (hS p).1 hp
    have he := (hpp.pow_dvd_iff_le_factorization hn0).1 hsq
    have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hpp.one_lt.le
    have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p := pow_le_pow_right₀ hp1 he
    have hpositive : (0 : ℚ) < p := by linarith
    have hpos : (0 : ℚ) < (p : ℚ) ^ n.factorization p := pow_pos hpositive _
    rw [add_div, div_self hpos.ne']
    linarith [one_div_le_one_div_of_le (pow_pos hpositive 2) hpow]
  have hbinary : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have hp := pow_le_pow_right₀ (show (1 : ℚ) ≤ 2 by norm_num) hm
    norm_num at hp
    linarith [one_div_le_one_div_of_le (show (0 : ℚ) < 1024 by norm_num) hp]
  have hpos (p : ℕ) (hp : p ∈ L) : 0 < β p :=
    lt_of_lt_of_le (by positivity) (hb _ (hLP hp)).1
  let F (q : ℕ) := (q+1) / 2 ^ (q+1).factorization 2 ≠ 1
  have hz : ∏ q ∈ L.filter F, β q ≤ (1-δ)/(1-3*δ) := by
    refine (prod_le_prod (fun q hq => (hpos q (mem_filter.mp hq).1).le)
      (fun q hq => (hb q (hLP (mem_filter.mp hq).1)).2)).trans ?_
    apply sparse_leaf (fun z hz => ((hS z).mp hz).1) _ hd hd' hsmall
    intro q hq
    obtain ⟨hqL, hne⟩ := mem_filter.mp hq
    have hqP := hP q (hLP hqL)
    have := Nat.odd_iff.mp (hqP.1.odd_of_ne_two hqP.2)
    exact ⟨by omega, hne, hleaf q hqL⟩
  have hm' : ∏ q ∈ L.filter (fun q => ¬ F q), β q ≤
      β 3 * β 7 * β 31 * β 127 * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (mem_filter.mp hq).1)).1)
      (fun q hq => ?_) (fun q hq => ⟨hpos q (mem_filter.mp hq).1,
        (hb q (hLP (mem_filter.mp hq).1)).2⟩) h1
    have he : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp (mem_filter.mp hq).2
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [he, mul_one] at hmul
    exact ⟨_, hmul.symm⟩
  have hL : ∏ q ∈ L, β q ≤ (1-δ)/(1-3*δ) *
      (β 3 * β 7 * β 31 * β 127 * (2048 / 2047)) := by
    rw [← prod_filter_mul_prod_filter_not L F]
    exact mul_le_mul hz hm' (prod_nonneg fun q hq => (hpos q (mem_filter.mp hq).1).le)
      (div_nonneg (by linarith) (by linarith))
  have hr := hratio.trans (square_loss hd hd' hsmall)
  have hleft := mul_le_mul hbinary hr (by positivity) (by norm_num)
  exact (not_lt_of_ge (hineq.trans (mul_le_mul hleft hL
    (prod_nonneg fun q hq => (hpos _ hq).le)
    (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (by nlinarith)))))) hfin

-- The main path weights are obtained by following the smallest possible
-- predecessors. Once c > 3, a predecessor p must be 1 modulo 3 since
-- otherwise 3 would be a smaller child. Thus p+1 is constrained modulo 6c.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (step_ge)

set_option maxHeartbeats 1500000 in
theorem weighted_pressure {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (ha : 10 ≤ padicValNat 2 n)
    (h3 : 3 ∉ S)
    (hu : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    {δ x y : ℚ} (hd : 0 ≤ δ) (hd' : δ < 1 / 3)
    (hx : 4/3 ≤ x ∧ x ≤ 2)
    (hxq : (q = 5 ∧ 4/3 * (6/5 * (20/18)) ≤ x) ∨
           (q = 11 ∧ 4/3 * (12/11 * (44/43 * (602/600))) ≤ x) ∨
           (23 ≤ q ∧ 4/3 * (24/22) ≤ x))
    (hy : y = 8/7 * (14/13 * (104/103 * (824/822))) ∨ (y = 1 ∧ n.factorization 7 ≠ 1))
    (hfin : 1025 / 1024 * (1 / (1 - δ ^ 2)) *
       ((1-δ)/(1-3*δ) * (x * y * (32/31 * (62/61 * (488/486))) *
          (128/127 * (1778/1776)) * (2048/2047))) < 2) :
    δ < ∑ z ∈ S, (1 : ℚ) / z := by
  let β (c : ℕ) : ℚ :=
    if c = 3 then x else
    if c = 5 then 6/5 * (20/18) else
    if c = 7 then y else
    if c = 11 then 12/11 * (44/43 * (602/600)) else
    if c = 13 then 14/13 * (104/103 * (824/822)) else
    if c = 31 then 32/31 * (62/61 * (488/486)) else
    if c = 43 then 44/43 * (602/600) else
    if c = 61 then 62/61 * (488/486) else
    if c = 103 then 104/103 * (824/822) else
    if c = 127 then 128/127 * (1778/1776) else
    ((c : ℚ)+1)/((c : ℚ)-1)
  have hy7 : n.factorization 7 = 1 → y = 8/7 * (14/13 * (104/103 * (824/822))) :=
    fun h => hy.resolve_right (fun hr => hr.2 h)
  have hB (p : ℕ) (hp : p ∈ n.primeFactors) (_ : p ≠ 2) (he : n.factorization p = 1) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    have hpp := (Nat.prime_of_mem_primeFactors hp).two_le
    unfold β
    split_ifs with h3' h5 h7 h11 h13 h31 h43 h61 h103 h127
    · subst p; norm_num; exact hx
    · subst p; norm_num
    · subst p; rw [hy7 he]; norm_num
    all_goals first | (subst p; norm_num) | exact ⟨one_add_le_B hpp, le_rfl⟩
  refine pressure hn hS ha h3 hd hd' β hB ?_ ?_ ?_
  · intro p hp hp2 pe c hc hc2 ce dv least diff
    have hb := (hB p hp hp2 pe).2
    have pp := Nat.prime_of_mem_primeFactors hp
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two hp2)
    have pos := pp.two_le
    by_cases c3 : c = 3
    · subst c
      have eq := hu p hp (by omega) (by omega)
      subst p
      rcases hxq with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hq, h⟩
      · norm_num [β] at h ⊢
        exact h
      · norm_num [β] at h ⊢
        exact h
      · apply step_ge (by decide : 2 ≤ 23) hq hb
        norm_num [β] at h ⊢
        exact h
    have three : 3 < c := by have := (Nat.prime_of_mem_primeFactors hc).two_le; omega
    have pm : p % 3 = 1 := by
      have h0 : p % 3 ≠ 0 := by
        intro h
        have h' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h)
        have := Nat.le_of_dvd (by omega : 0 < p+1) dv
        have h4 : c ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ Nat.prime_of_mem_primeFactors hc)
        omega
      omega
    have bad (r : ℕ) (hr : ¬ r.Prime) : p ≠ r := fun e => hr (e ▸ pp)
    have cases' : c = 5 ∨ c = 7 ∨ c = 11 ∨ c = 13 ∨ c = 31 ∨ c = 43 ∨
        c = 61 ∨ c = 103 ∨ c = 127 := by
      by_contra! h
      exact diff (by simp [β, c3, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2])
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step_ge (by decide : 2 ≤ 19) (by omega) hb (by norm_num [β])
    · have h7 := hy7 ce
      by_cases e : p = 13
      · subst p; norm_num [β, h7]
      exact step_ge (by decide : 2 ≤ 55) (by omega) hb (by norm_num [β, h7])
    · by_cases e : p = 43
      · subst p; norm_num [β]
      exact step_ge (by decide : 2 ≤ 109) (by omega) hb (by norm_num [β])
    · have := bad 25 (by norm_num)
      by_cases e : p = 103
      · subst p; norm_num [β]
      exact step_ge (by decide : 2 ≤ 181) (by omega) hb (by norm_num [β])
    · by_cases e : p = 61
      · subst p; norm_num [β]
      exact step_ge (by decide : 2 ≤ 247) (by omega) hb (by norm_num [β])
    · have h85 := bad 85 (by norm_num)
      have h343 := bad 343 (by norm_num)
      exact step_ge (by decide : 2 ≤ 601) (by omega) hb (by norm_num [β])
    · have := bad 121 (by norm_num)
      exact step_ge (by decide : 2 ≤ 487) (by omega) hb (by norm_num [β])
    · have := bad 205 (by norm_num)
      exact step_ge (by decide : 2 ≤ 823) (by omega) hb (by norm_num [β])
    · have h253 := bad 253 (by norm_num)
      have h1015 := bad 1015 (by norm_num)
      exact step_ge (by decide : 2 ≤ 1777) (by omega) hb (by norm_num [β])
  · have hy' : 1 ≤ y := by rcases hy with h | ⟨h, _⟩ <;> norm_num [h]
    norm_num [β]
    exact ⟨by linarith [hx.1], hy'⟩
  · simpa [β] using hfin

-- If 5 is simple, the absence of 13, 19 and 31 simultaneously would
-- lower the weights of both the 3-path and the 7-path.
set_option maxHeartbeats 600000 in
lemma five_gap {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (ha : 10 ≤ padicValNat 2 n)
    (h3 : 3 ∉ S)
    (hu : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5)
    (h13 : n.factorization 13 ≠ 1) (h19 : n.factorization 19 ≠ 1)
    (h31 : n.factorization 31 ≠ 1) :
    1/100 < ∑ z ∈ S, (1 : ℚ) / z := by
  let β (c : ℕ) : ℚ :=
    if c = 3 then 4/3 * (6/5 * (80/78)) else
    if c = 5 then 6/5 * (80/78) else
    if c = 7 then 8/7 * (98/96) else
    if c = 31 then 1 else ((c : ℚ)+1)/((c : ℚ)-1)
  have hB (p : ℕ) (hp : p ∈ n.primeFactors) (_ : p ≠ 2) (he : n.factorization p = 1) :
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    have hpp := (Nat.prime_of_mem_primeFactors hp).two_le
    have ne : p ≠ 31 := by rintro rfl; exact h31 he
    unfold β
    rw [if_neg ne]
    split_ifs <;> first | (subst p; norm_num) | exact ⟨one_add_le_B hpp, le_rfl⟩
  refine pressure hn hS ha h3 (by norm_num) (by norm_num) β hB ?_ (by norm_num [β]) (by norm_num [β])
  intro p hp hp2 pe c hc _ ce dv least diff
  have hb := (hB p hp hp2 pe).2
  have pp := Nat.prime_of_mem_primeFactors hp
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two hp2)
  have pos := pp.two_le
  by_cases c3 : c = 3
  · subst c
    have eq := hu p hp (by omega) (by omega)
    subst p
    norm_num [β]
  have c31 : c ≠ 31 := by rintro rfl; exact h31 ce
  have cc : c = 5 ∨ c = 7 := by
    by_contra! h
    exact diff (by simp [β, c3, c31, h.1, h.2])
  have np3 : p ≠ 3 := by
    intro e
    have := Nat.le_of_dvd (by omega : 0 < p+1) dv
    omega
  have h0 : p % 3 ≠ 0 := fun h =>
    np3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have pm : p % 3 = 1 := by omega
  rcases cc with rfl | rfl
  · have ne19 : p ≠ 19 := by rintro rfl; exact h19 pe
    have ne49 : p ≠ 49 := fun e => (by decide : ¬ Nat.Prime 49) (e ▸ pp)
    exact step_ge (by decide : 2 ≤ 79) (by omega) hb (by norm_num [β])
  · have ne13 : p ≠ 13 := by rintro rfl; exact h13 pe
    have ne55 : p ≠ 55 := fun e => (by decide : ¬ Nat.Prime 55) (e ▸ pp)
    exact step_ge (by decide : 2 ≤ 97) (by omega) hb (by norm_num [β])

lemma density_large {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (ha : 10 ≤ padicValNat 2 n)
    (h3 : 3 ∉ S)
    (hu : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    (hq : 23 ≤ q) :
    1/60 < ∑ z ∈ S, (1 : ℚ) / z :=
  weighted_pressure hn hS ha h3 hu (x := 4/3 * (24/22))
    (y := 8/7 * (14/13 * (104/103 * (824/822))))
    (by norm_num) (by norm_num) (by norm_num)
    (.inr (.inr ⟨hq, le_rfl⟩)) (.inl rfl) (by norm_num)

lemma density_eleven {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (ha : 10 ≤ padicValNat 2 n)
    (h3 : 3 ∉ S)
    (hu : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 11) :
    1/210 < ∑ z ∈ S, (1 : ℚ) / z :=
  weighted_pressure hn hS ha h3 hu (x := 4/3 * (12/11 * (44/43 * (602/600))))
    (y := 8/7 * (14/13 * (104/103 * (824/822))))
    (by norm_num) (by norm_num) (by norm_num)
    (.inr (.inl ⟨rfl, le_rfl⟩)) (.inl rfl) (by norm_num)

lemma density_five {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (ha : 10 ≤ padicValNat 2 n)
    (h3 : 3 ∉ S)
    (hu : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = 5)
    (h7 : n.factorization 7 ≠ 1) :
    1/40 < ∑ z ∈ S, (1 : ℚ) / z :=
  weighted_pressure hn hS ha h3 hu (x := 4/3 * (6/5 * (20/18))) (y := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (.inl ⟨rfl, le_rfl⟩) (.inr ⟨rfl, h7⟩) (by norm_num)

lemma sparse_binary {a : ℕ} {S : Finset ℕ} (ha : a % 2 = 0)
    (hbin : ∀ c : ℕ, c.Prime → c % 3 = 2 → c ∣ 2 ^ a + 1 → c ∈ S)
    (hs : ∑ z ∈ S, (1 : ℚ) / z ≤ 1 / 300) :
    16 ∣ a := by
  have low (p : ℕ) (hp : p ∈ S) : (1 : ℚ) / p ≤ 1 / 300 :=
    (single_le_sum (f := fun z : ℕ => (1 : ℚ) / z) (fun _ _ => by positivity) hp).trans hs
  have h4 : a % 4 ≠ 2 := by
    intro h
    have := low 5 (hbin 5 (by decide) (by decide) (five_dvd_two_pow_add_one h))
    norm_num at this
  have h8 : a % 8 ≠ 4 := by
    intro h
    have dv : 17 ∣ 2 ^ a + 1 := by
      rw [add_comm]
      exact one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 4) h
    have := low 17 (hbin 17 (by decide) (by decide) dv)
    norm_num at this
  have h16 : a % 16 ≠ 8 := by
    intro h
    have dv : 257 ∣ 2 ^ a + 1 := by
      rw [add_comm]
      exact one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8) h
    have := low 257 (hbin 257 (by norm_num) (by decide) dv)
    norm_num at this
  omega

-- Even a subset of the prime-power factors cannot give a product above 2.
lemma simple_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (ht : ∀ p ∈ T, n.factorization p = 1) :
    ∏ p ∈ T, (1 + p) ≤ 2 * ∏ p ∈ T, p := by
  have sub : T ⊆ n.primeFactors := by
    intro p hp
    have pos : 0 < n.factorization p := by rw [ht p hp]; decide
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact pos.ne'
  have bal := prod_eq_two_mul hn
  have fac := prod_primeFactors_pow_self hn.2.ne'
  rw [← prod_sdiff sub] at bal fac
  have hi : ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p ≤
      ∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p) :=
    prod_le_prod' fun p _ => Nat.le_add_left _ _
  have hp : 0 < ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    prod_pos fun p h => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1).pos _
  apply le_of_mul_le_mul_left _ hp
  have h1 : ∏ p ∈ T, (1 + p ^ n.factorization p) = ∏ p ∈ T, (1 + p) :=
    prod_congr rfl fun p h => by rw [ht p h, pow_one]
  have h2 : ∏ p ∈ T, p ^ n.factorization p = ∏ p ∈ T, p :=
    prod_congr rfl fun p h => by rw [ht p h, pow_one]
  rw [h1] at bal
  rw [h2] at fac
  refine (Nat.mul_le_mul_right _ hi).trans ?_
  rw [bal, mul_left_comm _ 2, fac]

lemma five_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (h7 : n.factorization 7 = 1) :
    (n.factorization 13 = 1 → n.factorization 19 ≠ 1 ∧ n.factorization 31 ≠ 1) ∧
    (n.factorization 19 = 1 → n.factorization 31 = 1 → n.factorization 61 ≠ 1) := by
  constructor
  · intro h13
    constructor
    · intro h19
      have := simple_budget hn {3,5,7,13,19} (by simp [h3,h5,h7,h13,h19])
      exact (by decide : ¬ (∏ p ∈ ({3,5,7,13,19} : Finset ℕ), (1 + p)) ≤
        2 * ∏ p ∈ ({3,5,7,13,19} : Finset ℕ), p) this
    · intro h31
      have := simple_budget hn {3,5,7,13,31} (by simp [h3,h5,h7,h13,h31])
      exact (by decide : ¬ (∏ p ∈ ({3,5,7,13,31} : Finset ℕ), (1 + p)) ≤
        2 * ∏ p ∈ ({3,5,7,13,31} : Finset ℕ), p) this
  · intro h19 h31 h61
    have := simple_budget hn {3,5,7,19,31,61} (by simp [h3,h5,h7,h19,h31,h61])
    exact (by decide : ¬ (∏ p ∈ ({3,5,7,19,31,61} : Finset ℕ), (1 + p)) ≤
      2 * ∏ p ∈ ({3,5,7,19,31,61} : Finset ℕ), p) this

-- Case 1, 23 ≤ q.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    1 / 60 < ∑ z ∈ S, (1 : ℚ) / z →
    (∃ q ∈ n.primeFactors, 23 ≤ q ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ ∃ k, p+1 = q*k ∧ k%6 = 4 ∧ ¬ q ∣ k))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- Case 2, q = 11.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    1 / 210 < ∑ z ∈ S, (1 : ℚ) / z →
    (∃ q ∈ n.primeFactors, q = 11 ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ ∃ k, p+1 = q*k ∧ k%6 = 4 ∧ ¬ q ∣ k))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- Case 3, q = 5.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    1 / 300 < ∑ z ∈ S, (1 : ℚ) / z →
    (n.factorization 7 ≠ 1 → 1 / 40 < ∑ z ∈ S, (1 : ℚ) / z) →
    (n.factorization 13 ≠ 1 → n.factorization 19 ≠ 1 → n.factorization 31 ≠ 1 →
      1 / 100 < ∑ z ∈ S, (1 : ℚ) / z) →
    (∃ q ∈ n.primeFactors, q = 5 ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ ∃ k, p+1 = q*k ∧ k%6 = 4 ∧ ¬ q ∣ k))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- Case 4, q = 5.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∑ z ∈ S, (1 : ℚ) / z) ≤ 1 / 300 →
    16 ∣ padicValNat 2 n → n.factorization 7 = 1 →
    (n.factorization 13 = 1 ∨ n.factorization 19 = 1 ∨ n.factorization 31 = 1) →
    (n.factorization 13 = 1 → n.factorization 19 ≠ 1 ∧ n.factorization 31 ≠ 1) →
    (n.factorization 19 = 1 → n.factorization 31 = 1 → n.factorization 61 ≠ 1) →
    (∃ q ∈ n.primeFactors, q = 5 ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ ∃ k, p+1 = q*k ∧ k%6 = 4 ∧ ¬ q ∣ k))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max 9 (max A (max B (max C D))), ?_⟩
  intro n hn S hS hc bad h3 ha ex src
  by_cases big : 10 ≤ padicValNat 2 n
  case neg => omega
  have n3 : 3 ∉ S := by
    intro h
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 3).mp h).2.2
    omega
  obtain ⟨q, hq, hmod, h9, e, uniq, rest⟩ := ex
  have qp := Nat.prime_of_mem_primeFactors hq
  have q2 : q ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def n Nat.prime_two] at e
    omega
  have qo := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
  have cases' : 23 ≤ q ∨ q = 11 ∨ q = 5 := by omega
  rcases cases' with large | rfl | rfl
  · have := hA n hn S hS hc bad h3 ha (density_large hn hS big n3 uniq large)
      ⟨q, hq, large, hmod, h9, e, uniq, rest⟩ src
    omega
  · have := hB n hn S hS hc bad h3 ha (density_eleven hn hS big n3 uniq)
      ⟨11, hq, rfl, hmod, h9, e, uniq, rest⟩ src
    omega
  · have seven := density_five hn hS big n3 uniq
    have gap := five_gap hn hS big n3 uniq
    rcases lt_or_ge (1/300 : ℚ) (∑ z ∈ S, (1 : ℚ) / z) with dense | sparse
    · have := hC n hn S hS hc bad h3 ha dense seven gap
        ⟨5, hq, rfl, hmod, h9, e, uniq, rest⟩ src
      omega
    · have h7 : n.factorization 7 = 1 := by
        by_contra h
        linarith [seven h]
      have hchoices : n.factorization 13 = 1 ∨ n.factorization 19 = 1 ∨ n.factorization 31 = 1 := by
        by_contra! h
        linarith [gap h.1 h.2.1 h.2.2]
      have exclude := five_exclusions hn h3 e h7
      have := hD n hn S hS hc bad h3 ha sparse (sparse_binary ha rest.2.1 sparse)
        h7 hchoices exclude.1 exclude.2 ⟨5, hq, rfl, hmod, h9, e, uniq, rest⟩ src
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H1_R3
