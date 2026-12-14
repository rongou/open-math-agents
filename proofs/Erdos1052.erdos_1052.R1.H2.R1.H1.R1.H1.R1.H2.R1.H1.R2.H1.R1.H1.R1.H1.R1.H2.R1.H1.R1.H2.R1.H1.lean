import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! Divisibility and the binary valuation bound along an indexed prime chain. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
  (ordinary_prime_exponent)

private lemma erdos1052_chain_prime_gt_three {r : ℕ} (hr : r.Prime) (hm : r % 3 = 1) :
    3 < r := by
  have := hr.two_le
  omega

private lemma erdos1052_chain_dvd_of_dvd_two_mul {r n : ℕ}
    (hr : r.Prime) (hgt : 3 < r) (hd : r ∣ 2 * n) : r ∣ n := by
  refine (hr.dvd_mul.mp hd).resolve_left ?_
  intro h
  have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n a q H ha hperfect hkernel hq hqn hqmod m p h htree hsteps
  let factor (r : ℕ) := 1 + r ^ n.factorization r
  have hbalance : ∏ r ∈ n.primeFactors, factor r = 2 * n := prod_eq_two_mul hperfect
  have hfactor {r : ℕ} (hr : r.Prime) (hgt : 3 < r) (hrn : r ∣ n) :
      factor r = r + 1 := by
    have hexp := ordinary_prime_exponent hperfect hkernel hr (by omega) (by omega) hrn
    simp [factor, hexp, Nat.add_comm]
  have hplus {r : ℕ} (hr : r.Prime) (hgt : 3 < r) (hrn : r ∣ n) :
      r + 1 ∣ 2 * n := by
    have hmem := Nat.mem_primeFactors.mpr ⟨hr, hrn, hperfect.2.ne'⟩
    rw [← hfactor hr hgt hrn, ← hbalance]
    exact dvd_prod_of_mem factor hmem
  have hreachable {t : ℕ}
      (ht : Relation.ReflTransGen
        (fun u v : ℕ => v ∈ (u + 1).primeFactors.filter (3 < ·)) q t) :
      t.Prime ∧ 3 < t ∧ t ∣ n := by
    induction ht with
    | refl => exact ⟨hq, erdos1052_chain_prime_gt_three hq hqmod, hqn⟩
    | tail _ hedge ih =>
      obtain ⟨hmem, hgt⟩ := mem_filter.mp hedge
      have hr := Nat.prime_of_mem_primeFactors hmem
      have hd := (Nat.dvd_of_mem_primeFactors hmem).trans (hplus ih.1 ih.2.1 ih.2.2)
      exact ⟨hr, hgt, erdos1052_chain_dvd_of_dvd_two_mul hr hgt hd⟩
  -- Follow the indexed chain backwards from its reachable endpoint.
  have hend := hreachable htree
  have hback : ∀ k ≤ m, (p (m - k)).Prime ∧ 3 < p (m - k) ∧ p (m - k) ∣ n := by
    intro k
    induction k with
    | zero => simpa only [Nat.sub_zero] using fun _ : 0 ≤ m => hend
    | succ k ih =>
      intro hk
      obtain ⟨hr, _, hmod, _, _, _, _, heq⟩ :=
        hsteps (m - (k + 1)) (by omega)
      have hgt := erdos1052_chain_prime_gt_three hr hmod
      have hprev : m - (k + 1) + 1 = m - k := by omega
      rw [hprev] at heq
      obtain ⟨hs, hsgt, hsn⟩ := ih (by omega)
      have hd : p (m - (k + 1)) ∣ p (m - k) + 1 :=
        ⟨2 ^ h (m - (k + 1)), by rw [heq, Nat.mul_comm]⟩
      exact ⟨hr, hgt, erdos1052_chain_dvd_of_dvd_two_mul hr hgt
        (hd.trans (hplus hs hsgt hsn))⟩
  have hall (i : ℕ) (hi : i ≤ m) : (p i).Prime ∧ 3 < p i ∧ p i ∣ n := by
    simpa only [show m - (m - i) = i by omega] using hback (m - i) (by omega)
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨hp, hgt, hpn⟩ := hall i hi
    exact ⟨hpn, hplus hp hgt hpn⟩
  -- The ascending chain uses a different product factor for each exponent.
  have hmono : StrictMonoOn p (Set.Iic m) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    change p i < p (i + 1)
    obtain ⟨hr, _, _, _, hpos, _, _, heq⟩ := hsteps i hi
    have htwo : 2 ≤ 2 ^ h i := Nat.le_self_pow (Nat.ne_of_gt hpos) 2
    have hmul := Nat.mul_le_mul_right (p i) htwo
    have := hr.two_le
    omega
  have hinj : Set.InjOn (fun i => p (i + 1)) (↑(range m) : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i < m := mem_range.mp hi
    have hj' : j < m := mem_range.mp hj
    have he := hmono.injOn (show i + 1 ≤ m by omega) (show j + 1 ≤ m by omega) heq
    omega
  have hsub : (range m).image (fun i => p (i + 1)) ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    have hi' := mem_range.mp hi
    obtain ⟨hp, _, hpn⟩ := hall (i + 1) (by omega)
    exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hperfect.2.ne'⟩
  have hdvd : 2 ^ (∑ i ∈ range m, h i) ∣ 2 * n := by
    calc
      2 ^ (∑ i ∈ range m, h i) = ∏ i ∈ range m, 2 ^ h i :=
        (prod_pow_eq_pow_sum _ _ _).symm
      _ ∣ ∏ i ∈ range m, factor (p (i + 1)) := by
        apply prod_dvd_prod_of_dvd
        intro i hi
        have hi' := mem_range.mp hi
        obtain ⟨hp, hgt, hpn⟩ := hall (i + 1) (by omega)
        obtain ⟨_, _, _, _, _, _, _, heq⟩ := hsteps i hi'
        rw [hfactor hp hgt hpn, heq]
        exact ⟨p i, rfl⟩
      _ = ∏ r ∈ (range m).image (fun i => p (i + 1)), factor r :=
        (prod_image hinj).symm
      _ ∣ ∏ r ∈ n.primeFactors, factor r := prod_dvd_prod_of_subset _ _ _ hsub
      _ = 2 * n := hbalance
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htwo : (2 : ℕ) ≠ 0 := by decide
  have hbudget := (padicValNat_dvd_iff_le (Nat.mul_ne_zero htwo hperfect.2.ne')).mp hdvd
  rw [padicValNat.mul htwo hperfect.2.ne', padicValNat_self, ← ha, Nat.add_comm] at hbudget
  exact hbudget
