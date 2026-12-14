import OMAStatements.S_mo_429059
import Mathlib

namespace OMA.R_mo_429059_R1

open scoped Classical
open OMA.S_mo_429059 (SmoothAndRough)

noncomputable section

private theorem odd_subset_sum_le (T : Finset ℕ) {k : ℕ} (hk : Odd k) :
    (∑ s ∈ T.powerset.filter (fun s ↦ s.card ≤ k), (-1 : ℝ) ^ s.card) ≤
      if T = ∅ then 1 else 0 := by
  by_cases he : T = ∅
  · subst T
    simp [Finset.filter_singleton]
  have hcard : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  have hfiber : ((T.powerset.filter (fun s ↦ s.card ≤ k)) : Set (Finset ℕ)).MapsTo Finset.card
      (Finset.range (k + 1)) := by
    intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hs
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hs.2)
  have hsum : (∑ s ∈ T.powerset.filter (fun s ↦ s.card ≤ k), (-1 : ℝ) ^ s.card) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (T.card.choose j : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hfiber]
    apply Finset.sum_congr rfl
    intro j hj
    have hs : ((T.powerset.filter (fun s ↦ s.card ≤ k)).filter (fun s ↦ s.card = j)) =
        T.powersetCard j := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      grind
    rw [hs, Finset.sum_powersetCard]
    simp [nsmul_eq_mul, mul_comm]
  rw [hsum, hd, if_neg he]
  have h : (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * ((d + 1).choose j : ℝ)) =
      (-1 : ℝ) ^ k * (d.choose k : ℝ) := by
    exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := d) (m := k))
  rw [h, hk.neg_one_pow]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)

/-- Odd-truncated Bonferroni with errors around a product model. -/
private theorem bonferroni_exists (A P : Finset ℕ) (E : ℕ → ℕ → Prop) (g : ℕ → ℝ)
    {k : ℕ} (hk : Odd k) (hA : A.Nonempty) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (htail : (∏ p ∈ P, (1 + 2 * g p)) ≤ (2 : ℝ) ^ k * (∏ p ∈ P, (1 - g p)) / 4)
    (herr : (∑ S ∈ P.powerset.filter (fun S ↦ S.card ≤ k),
      |((A.filter fun n ↦ ∀ p ∈ S, E n p).card : ℝ) - A.card * ∏ p ∈ S, g p|) ≤
        A.card * (∏ p ∈ P, (1 - g p)) / 4) :
    ∃ n ∈ A, ∀ p ∈ P, ¬ E n p := by
  let Q := P.powerset.filter (fun S ↦ S.card ≤ k)
  let U := P.powerset.filter (fun S ↦ ¬ S.card ≤ k)
  let c (S : Finset ℕ) : ℝ := (-1 : ℝ) ^ S.card
  let a (S : Finset ℕ) : ℝ := (A.filter fun n ↦ ∀ p ∈ S, E n p).card
  let w (S : Finset ℕ) : ℝ := ∏ p ∈ S, g p
  let V : ℝ := ∏ p ∈ P, (1 - g p)
  have hV : 0 < V := Finset.prod_pos fun p hp ↦ sub_pos.mpr (hg p hp).2
  have hAc : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hcabs (S : Finset ℕ) : |c S| = 1 := by simp [c, abs_pow]
  have hw (S : Finset ℕ) (hS : S ⊆ P) : 0 ≤ w S :=
    Finset.prod_nonneg fun p hp ↦ (hg p (hS hp)).1
  have hprod : (∑ S ∈ P.powerset, c S * w S) = V := by
    calc
      _ = ∑ S ∈ P.powerset, ∏ p ∈ S, -g p := by
        simp only [c, w, Finset.prod_neg]
      _ = ∏ p ∈ P, (1 + -g p) := (Finset.prod_one_add _).symm
      _ = V := by simp only [V, sub_eq_add_neg]
  have hsplit : (∑ S ∈ Q, c S * w S) + (∑ S ∈ U, c S * w S) = V := by
    rw [show (∑ S ∈ Q, c S * w S) + (∑ S ∈ U, c S * w S) =
      ∑ S ∈ P.powerset, c S * w S from Finset.sum_filter_add_sum_filter_not _ _ _]
    exact hprod
  have htail' : (∑ S ∈ U, c S * w S) ≤ V / 4 := by
    apply (mul_le_mul_iff_right₀ (a := (2 : ℝ) ^ k) (by positivity)).mp
    calc
      _ = ∑ S ∈ U, (c S * w S) * (2 : ℝ) ^ k := by
        rw [mul_comm, Finset.sum_mul]
      _ ≤ ∑ S ∈ U, ∏ p ∈ S, (2 * g p) := by
        apply Finset.sum_le_sum
        intro S hS
        obtain ⟨hSP, hSk⟩ := Finset.mem_filter.mp hS
        have hw' := hw S (Finset.mem_powerset.mp hSP)
        have hc : c S ≤ 1 := (le_abs_self _).trans_eq (hcabs S)
        have hk' : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ S.card :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt (lt_of_not_ge hSk))
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        calc
          _ ≤ (1 * w S) * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw') (by positivity)
          _ = (2 : ℝ) ^ k * w S := by ring
          _ ≤ (2 : ℝ) ^ S.card * w S := mul_le_mul_of_nonneg_right hk' hw'
      _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, (2 * g p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro S hS _
        exact Finset.prod_nonneg fun p hp ↦ mul_nonneg (by norm_num) (hg p (Finset.mem_powerset.mp hS hp)).1
      _ = ∏ p ∈ P, (1 + 2 * g p) := (Finset.prod_one_add _).symm
      _ ≤ (2 : ℝ) ^ k * (V / 4) := by simpa only [V, mul_div_assoc] using htail
  have hmodel : V - V / 4 ≤ ∑ S ∈ Q, c S * w S := by linarith
  have hcompare : (A.card : ℝ) * (∑ S ∈ Q, c S * w S) ≤
      (∑ S ∈ Q, c S * a S) + A.card * V / 4 := by
    calc
      _ = ∑ S ∈ Q, c S * (A.card * w S) := by rw [Finset.mul_sum]; ac_rfl
      _ ≤ ∑ S ∈ Q, (c S * a S + |a S - A.card * w S|) := by
        apply Finset.sum_le_sum
        intro S _
        have h := le_abs_self (c S * ((A.card : ℝ) * w S - a S))
        rw [abs_mul, hcabs, one_mul, abs_sub_comm] at h
        linarith only [h]
      _ = (∑ S ∈ Q, c S * a S) + ∑ S ∈ Q, |a S - A.card * w S| :=
        Finset.sum_add_distrib
      _ ≤ _ := add_le_add_right herr _
  have hpositive : 0 < ∑ S ∈ Q, c S * a S := by
    have hlower := mul_le_mul_of_nonneg_left hmodel hAc.le
    linarith only [hcompare, hlower, mul_pos hAc hV]
  by_contra! hnone
  have hcount (S : Finset ℕ) : a S = ∑ n ∈ A, if (∀ p ∈ S, E n p) then (1 : ℝ) else 0 := by
    simp only [a, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    split <;> simp
  have hnonpos : (∑ S ∈ Q, c S * a S) ≤ 0 := by
    simp only [hcount, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro n hn
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    let T := P.filter (E n)
    have hT : T ≠ ∅ := by
      obtain ⟨p, hp, he⟩ := hnone n hn
      exact Finset.nonempty_iff_ne_empty.mp ⟨p, Finset.mem_filter.mpr ⟨hp, he⟩⟩
    have hsets : (Q.filter fun S ↦ ∀ p ∈ S, E n p) =
        T.powerset.filter (fun S ↦ S.card ≤ k) := by
      ext S
      simp only [Q, T, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
      aesop
    rw [hsets]
    simpa only [c, if_neg hT] using odd_subset_sum_le T hk
  exact hpositive.not_ge hnonpos

/-- The factor list, with multiplicity, gives a completely multiplicative sign away from zero. -/
private theorem liouville_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    OMA.S_mo_429059.Liouville (a * b) = OMA.S_mo_429059.Liouville a * OMA.S_mo_429059.Liouville b := by
  have h := (Nat.perm_primeFactorsList_mul ha hb).length_eq
  rw [List.length_append] at h
  simp only [OMA.S_mo_429059.Liouville, h, pow_add]

/-- Each input has one of the two signs, regardless of its factor count. -/
private theorem liouville_sign (n : ℕ) : OMA.S_mo_429059.Liouville n = 1 ∨ OMA.S_mo_429059.Liouville n = -1 := by
  unfold OMA.S_mo_429059.Liouville
  induction n.primeFactorsList.length with
  | zero => exact Or.inl (pow_zero _)
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> simp [h]

/-- Paired smooth-and-rough points with a Liouville-negative multiplier give both signs. -/
private theorem both_signs_of_affine_pairs
    (h : ∀ M : ℕ, ∃ n m q : ℕ, M < n ∧ M < m ∧ SmoothAndRough n ∧ SmoothAndRough m ∧
      m + 1 = q * (n + 1) ∧ OMA.S_mo_429059.Liouville q = -1) :
    Set.Infinite {n : ℕ | SmoothAndRough n ∧ OMA.S_mo_429059.Liouville (n + 1) = 1} ∧
    Set.Infinite {n : ℕ | SmoothAndRough n ∧ OMA.S_mo_429059.Liouville (n + 1) = -1} := by
  have witnesses (M : ℕ) :
      (∃ n > M, SmoothAndRough n ∧ OMA.S_mo_429059.Liouville (n + 1) = 1) ∧
      (∃ n > M, SmoothAndRough n ∧ OMA.S_mo_429059.Liouville (n + 1) = -1) := by
    obtain ⟨n, m, q, hn, hm, hsn, hsm, heq, hq⟩ := h M
    have hqn : q ≠ 0 := by
      intro hzero
      simp [hzero] at heq
    have hflip : OMA.S_mo_429059.Liouville (m + 1) = -OMA.S_mo_429059.Liouville (n + 1) := by
      rw [heq, liouville_mul hqn (Nat.succ_ne_zero n), hq, neg_one_mul]
    rcases liouville_sign (n + 1) with hs | hs
    · exact ⟨⟨n, hn, hsn, hs⟩, ⟨m, hm, hsm, by simpa [hs] using hflip⟩⟩
    · exact ⟨⟨m, hm, hsm, by simpa [hs] using hflip⟩, ⟨n, hn, hsn, hs⟩⟩
  constructor <;> apply Set.infinite_of_forall_exists_gt <;> intro M
  · obtain ⟨n, hgt, hn⟩ := (witnesses M).1
    exact ⟨n, hn, hgt⟩
  · obtain ⟨n, hgt, hn⟩ := (witnesses M).2
    exact ⟨n, hn, hgt⟩

/-- It is sufficient to construct unboundedly many pairs on the affine line `m = 2n+1`. -/
private theorem both_signs_of_double_add_one
    (h : ∀ M : ℕ, ∃ n > M, SmoothAndRough n ∧ SmoothAndRough (2 * n + 1)) :
    Set.Infinite {n : ℕ | SmoothAndRough n ∧ OMA.S_mo_429059.Liouville (n + 1) = 1} ∧
    Set.Infinite {n : ℕ | SmoothAndRough n ∧ OMA.S_mo_429059.Liouville (n + 1) = -1} := by
  apply both_signs_of_affine_pairs
  intro M
  obtain ⟨n, hgt, hn, hn'⟩ := h M
  refine ⟨n, 2 * n + 1, 2, hgt, by omega, hn, hn', by omega, ?_⟩
  simp [OMA.S_mo_429059.Liouville, Nat.primeFactorsList_prime Nat.prime_two]

/-- Common dyadic cutoffs imply the pointwise cutoffs at every point of the interval. -/
private theorem of_common_cutoffs {X n : ℕ} (hX : 16 ≤ X) (hlo : X ≤ n) (hhi : n ≤ 4 * X + 1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n →
      (p : ℝ) ≤ Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ))))
    (hr : ∀ p : ℕ, p.Prime → p ∣ n →
      ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊ ≤ p) : SmoothAndRough n := by
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast (show 3 ≤ X by omega)
  have hX0 : 0 < (X : ℝ) := by linarith
  have hnX : (X : ℝ) ≤ n := by exact_mod_cast hlo
  have hnU : (n : ℝ) ≤ 4 * X + 1 := by exact_mod_cast hhi
  have hn0 : 0 < (n : ℝ) := hX0.trans_le hnX
  have hlogX : 1 < Real.log (X : ℝ) :=
    (Real.lt_log_iff_exp_lt hX0).mpr (Real.exp_one_lt_three.trans_le hX3)
  have hlogXn : Real.log (X : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hX0 hnX
  have hlognU : Real.log (n : ℝ) ≤ Real.log (4 * X + 1 : ℝ) := Real.log_le_log hn0 hnU
  have hlogn : 1 < Real.log (n : ℝ) := hlogX.trans_le hlogXn
  have hloglogn : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn
  have hd : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (4 * X + 1 : ℝ)) :=
    Real.log_le_log (by linarith) hlognU
  refine ⟨by omega, fun p hp hpn ↦ ⟨?_, ?_⟩⟩
  · calc
      _ ≤ Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4)) := by
        apply Real.exp_le_exp.mpr
        exact Real.rpow_le_rpow (by linarith) hlognU (by norm_num)
      _ ≤ (⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (p : ℝ) := by exact_mod_cast hr p hp hpn
  · apply (hs p hp hpn).trans
    rw [Real.rpow_def_of_pos hn0, mul_one_div]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ Real.log (n : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)) :=
        div_le_div_of_nonneg_right hlogXn (hloglogn.le.trans hd)
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) hloglogn hd

/-- A lower bound for pairs with simultaneously smooth entries, before sifting small primes. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ X ≥ max M 16,
    let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
    let A := (Finset.Icc X (2 * X)).filter fun n ↦
      ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
    Nat.sqrt X ≤ A.card

/-- Moment discrepancies for small-prime divisibility of smooth pairs. The local densities
may depend on the scale. The moment order bounds the number of primes in the tested moduli. -/
def H2 : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀,
    let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
    let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
    let A := (Finset.Icc X (2 * X)).filter fun n ↦
      ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
    let P := (Finset.range z).filter Nat.Prime
    ∃ (g : ℕ → ℝ) (k : ℕ),
      (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) ∧ Odd k ∧ k ≤ 2 * Nat.sqrt (Nat.log2 X) + 1 ∧
      (∏ p ∈ P, (1 + 2 * g p)) ≤ (2 : ℝ) ^ k * (∏ p ∈ P, (1 - g p)) / 4 ∧
      (∑ S ∈ P.powerset.filter (fun S ↦ S.card ≤ k),
        |((A.filter fun n ↦ ∀ p ∈ S, p ∣ n * (2 * n + 1)).card : ℝ) -
          A.card * ∏ p ∈ S, g p|) ≤ A.card * (∏ p ∈ P, (1 - g p)) / 4

theorem main : H1 → H2 → type_of% @OMA.S_mo_429059.main := by
  intro h₁ h₂
  apply both_signs_of_double_add_one
  intro M
  obtain ⟨X₀, h₂⟩ := h₂
  obtain ⟨X, hX, hcount⟩ := h₁ (max X₀ (M + 1))
  have hX₀ : X₀ ≤ X := by omega
  have hX16 : 16 ≤ X := by omega
  have hXM : M < X := by omega
  let y := Real.exp (Real.log (X : ℝ) / Real.log (Real.log (4 * X + 1 : ℝ)))
  let z := ⌈Real.exp ((Real.log (4 * X + 1 : ℝ)) ^ ((1 : ℝ) / 4))⌉₊
  let A := (Finset.Icc X (2 * X)).filter fun n ↦
    ∀ p : ℕ, p.Prime → p ∣ n * (2 * n + 1) → (p : ℝ) ≤ y
  let P := (Finset.range z).filter Nat.Prime
  have hA : A.Nonempty := by
    apply Finset.card_pos.mp
    change Nat.sqrt X ≤ A.card at hcount
    exact (Nat.sqrt_pos.mpr (by omega)).trans_le hcount
  obtain ⟨g, k, hg, hk, _, htail, herr⟩ := h₂ X hX₀
  obtain ⟨n, hn, hrough⟩ := bonferroni_exists A P (fun n p ↦ p ∣ n * (2 * n + 1)) g hk hA hg htail herr
  obtain ⟨hI, hsmooth⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hI
  have hpz (p : ℕ) (hp : p.Prime) (hd : p ∣ n * (2 * n + 1)) : z ≤ p := by
    by_contra! hlt
    exact hrough p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩) hd
  refine ⟨n, hXM.trans_le hn₁, ?_, ?_⟩
  · exact of_common_cutoffs hX16 hn₁ (by omega)
      (fun p hp hd ↦ hsmooth p hp (dvd_mul_of_dvd_left hd _))
      (fun p hp hd ↦ hpz p hp (dvd_mul_of_dvd_left hd _))
  · exact of_common_cutoffs hX16 (by omega) (by omega)
      (fun p hp hd ↦ hsmooth p hp (dvd_mul_of_dvd_right hd _))
      (fun p hp hd ↦ hpz p hp (dvd_mul_of_dvd_right hd _))

end

end OMA.R_mo_429059_R1
