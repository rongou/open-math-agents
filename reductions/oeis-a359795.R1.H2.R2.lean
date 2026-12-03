import OMAReductions.R_oeis_a359795_R1
import Mathlib

/-!
# Odd collisions in OEIS A359795

In RoaringRagnar's reduction (PR 72405) the two row magnitudes come from an
ordinary squarefree odd index and four times a squarefree odd index.
Equal prime-factor counts, with multiplicity, correspond to |S| = |T| + 2.
Complementing subsets gives the same descending factorial on both sides.
The leading terms locate the product ratio exactly. The low three binary
digits then impose a strict ordering of the two reciprocal sums.

The second exclusion applies to an exceptional triple with positive
weight exponents r, r+1, s, where r+2 ≤ s ≤ 5r+7, against any ordinary row.
The set indices used below are zero-based.

The independent reduction by jknollm (PR 126343) excludes three ordinary
weights against three exceptional weights and separates the odd cases by
cardinality. This file uses only the original merged reduction.

Source: https://oeis.org/A359795
Credit: @YizhiJiao
-/

namespace OMA.R_oeis_a359795_R1_H2_R2

namespace Leading

theorem reciprocalTotal_eq (S T : Finset ℕ) (hc : S.card = T.card + 2)
    (he : (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, (2 : ℕ) ^ (i + 1)) =
      ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, (2 : ℕ) ^ (i + 1)) :
    (∑ J ∈ S.powerset, ((S.card - J.card).factorial : ℚ) *
      ∏ i ∈ J, ((2 : ℚ) ^ (i + 1))⁻¹) =
    ∑ J ∈ T.powerset, ((S.card - J.card).factorial : ℚ) *
      ∏ i ∈ J, ((2 : ℚ) ^ (i + 1))⁻¹ := by
  let w (i : ℕ) : ℚ := 2 ^ (i + 1)

  let reciprocalSum (S : Finset ℕ) : ℚ := ∑ i ∈ S, (w i)⁻¹

  let row (b : ℕ) (S : Finset ℕ) : ℚ :=
    ∑ I ∈ S.powerset, (b.ascFactorial I.card : ℚ) * ∏ i ∈ I, w i

  let leading (b : ℕ) (S : Finset ℕ) : ℚ :=
    (b.ascFactorial S.card : ℚ) * ∏ i ∈ S, w i

  let normalized (b : ℕ) (S : Finset ℕ) : ℚ := row b S / leading b S

  have reciprocalSum_insert (i : ℕ) (S : Finset ℕ) (hi : i ∉ S) :
      reciprocalSum (insert i S) = (w i)⁻¹ + reciprocalSum S := by
    simp only [reciprocalSum, Finset.sum_insert hi]

  have w_pos (i : ℕ) : 0 < w i := by unfold w; positivity

  have leading_pos {b : ℕ} (hb : 0 < b) (S : Finset ℕ) :
      0 < leading b S := by
    obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
    have hcast : 0 < ((a + 1).ascFactorial S.card : ℚ) := by
      exact_mod_cast Nat.ascFactorial_pos a S.card
    exact mul_pos hcast (Finset.prod_pos fun i _ => w_pos i)

  have row_insert (b i : ℕ) {S : Finset ℕ} (hi : i ∉ S) :
      row b (insert i S) = row b S + (b : ℚ) * w i * row (b + 1) S := by
    simp only [row, Finset.sum_powerset_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro I hI
    have hiI : i ∉ I := fun h => hi (Finset.mem_powerset.mp hI h)
    rw [Finset.card_insert_of_notMem hiI, Finset.prod_insert hiI,
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    push_cast
    ring

  have normalized_insert {b i : ℕ} {S : Finset ℕ} (hb : 0 < b) (hi : i ∉ S) :
      normalized b (insert i S) = normalized (b + 1) S +
        (w i)⁻¹ / ((b : ℚ) + S.card) * normalized b S := by
    have hp : 0 < leading b S := leading_pos hb S
    have hp' : 0 < leading (b + 1) S := leading_pos (by omega) S
    have hw : w i ≠ 0 := (w_pos i).ne'
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hk : (b : ℚ) + S.card ≠ 0 := by positivity
    have h₁ : leading b (insert i S) = leading b S * (w i * ((b : ℚ) + S.card)) := by
      simp only [leading, Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
        Nat.ascFactorial_succ]
      push_cast
      ring
    have h₂ : leading b (insert i S) = (b : ℚ) * w i * leading (b + 1) S := by
      simp only [leading, Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
        Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
      push_cast
      ring
    conv_lhs => dsimp only [normalized]
    rw [row_insert b i hi, add_div, add_comm]
    congr 1
    · rw [h₂]
      dsimp only [normalized]
      field_simp [hw, hbq, hp'.ne']
    · rw [h₁]
      dsimp only [normalized]
      field_simp [hw, hk, hp.ne']

  have reciprocal_range (k : ℕ) :
      reciprocalSum (Finset.range k) = 1 - ((2 : ℚ) ^ k)⁻¹ := by
    induction k with
    | zero => simp [reciprocalSum]
    | succ k ih =>
      rw [Finset.range_add_one, reciprocalSum_insert k (Finset.range k) (by simp), ih]
      dsimp only [w]
      simp only [pow_succ, mul_inv_rev]
      norm_num
      ring

  have reciprocal_lt_one (S : Finset ℕ) : reciprocalSum S < 1 := by
    obtain ⟨k, hk⟩ := S.bddAbove
    have hs : S ⊆ Finset.range (k + 1) := fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hk hi))
    have hle : reciprocalSum S ≤ reciprocalSum (Finset.range (k + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => inv_nonneg.mpr (w_pos i).le
    rw [reciprocal_range] at hle
    have hp : (0 : ℚ) < ((2 : ℚ) ^ (k + 1))⁻¹ := by positivity
    linarith

  have reciprocal_lt_half {S : Finset ℕ} (hS : 0 ∉ S) : reciprocalSum S < 1 / 2 := by
    have h := reciprocal_lt_one (insert 0 S)
    rw [reciprocalSum_insert 0 S hS] at h
    norm_num [w] at h
    linarith

  have reciprocal_nonneg (S : Finset ℕ) : 0 ≤ reciprocalSum S :=
    Finset.sum_nonneg fun i _ => inv_nonneg.mpr (w_pos i).le

  have normalized_lower (b : ℕ) (S : Finset ℕ) (hb : 0 < b) :
      1 + reciprocalSum S / ((b : ℚ) + S.card - 1) ≤ normalized b S := by
    induction S using Finset.induction_on generalizing b with
    | empty => simp [reciprocalSum, normalized, row, leading]
    | @insert i S hi ih =>
      rw [normalized_insert hb hi, reciprocalSum_insert i S hi,
        Finset.card_insert_of_notMem hi]
      push_cast
      have hbq : (1 : ℚ) ≤ b := by exact_mod_cast hb
      have hK : 0 < (b : ℚ) + S.card := by positivity
      have h₁ := ih (b + 1) (by omega)
      push_cast at h₁
      rw [show (b : ℚ) + 1 + S.card - 1 = b + S.card by ring] at h₁
      have h₂ : 1 ≤ normalized b S := by
        have hcard : (0 : ℚ) ≤ S.card := by positivity
        have hden : 0 ≤ (b : ℚ) + S.card - 1 := by linarith
        have hh := div_nonneg (reciprocal_nonneg S) hden
        linarith [ih b hb]
      rw [show (b : ℚ) + (S.card + 1) - 1 = b + S.card by ring, add_div]
      have h₃ : 0 ≤ (w i)⁻¹ / ((b : ℚ) + S.card) :=
        div_nonneg (inv_nonneg.mpr (w_pos i).le) hK.le
      nlinarith [mul_le_mul_of_nonneg_left h₂ h₃]

  have upper_step (b : ℕ) (T : Finset ℕ) (hb : 0 < b) (hz : 0 ∉ T) :
      (1 + reciprocalSum T / max 1 ((b : ℚ) + T.card - 2)) / ((b : ℚ) + T.card) ≤
        1 / max 1 ((b : ℚ) + T.card - 1) := by
    by_cases hsmall : b + T.card = 1
    · have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
      have hb1 : b = 1 := by omega
      simp [hT, hb1, reciprocalSum]
    · have hK : (2 : ℚ) ≤ (b : ℚ) + T.card := by exact_mod_cast (show 2 ≤ b + T.card by omega)
      let K : ℚ := (b : ℚ) + T.card
      change 2 ≤ K at hK
      change (1 + reciprocalSum T / max 1 (K - 2)) / K ≤ 1 / max 1 (K - 1)
      rw [max_eq_right (show (1 : ℚ) ≤ K - 1 by linarith)]
      let E : ℚ := max 1 (K - 2)
      change (1 + reciprocalSum T / E) / K ≤ 1 / (K - 1)
      have hE : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_left ..)
      have hEbound : K - 1 ≤ 2 * E := by
        have h₁ : 1 ≤ E := le_max_left ..
        have h₂ : K - 2 ≤ E := le_max_right ..
        linarith
      have hY := (reciprocal_lt_half hz).le
      have hYD : reciprocalSum T * (K - 1) ≤ E :=
        calc
          reciprocalSum T * (K - 1) ≤ 1 / 2 * (K - 1) :=
            mul_le_mul_of_nonneg_right hY (by linarith)
          _ ≤ E := by linarith
      have hprod : reciprocalSum T / E * (K - 1) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hE, one_mul]
        exact hYD
      rw [div_le_div_iff₀ (by linarith : 0 < K) (by linarith : 0 < K - 1)]
      linarith

  have normalized_upper (b : ℕ) (S : Finset ℕ) (hb : 0 < b) :
      normalized b S ≤ 1 + reciprocalSum S / max 1 ((b : ℚ) + S.card - 2) := by
    revert b
    refine Finset.strongInductionOn S ?_
    intro S ih b hb
    ·
      by_cases hempty : S = ∅
      · simp [hempty, reciprocalSum, normalized, row, leading]
      · have hs : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        let i := S.min' hs
        have hi : i ∈ S := Finset.min'_mem S hs
        let T := S.erase i
        have hiT : i ∉ T := Finset.notMem_erase i S
        have hTS : T ⊂ S := Finset.erase_ssubset hi
        have hT0 : 0 ∉ T := by
          intro h0
          have h0S := Finset.mem_of_mem_erase h0
          have hmin : i ≤ 0 := Finset.min'_le S 0 h0S
          have hi0 : i = 0 := Nat.eq_zero_of_le_zero hmin
          exact hiT (by simpa only [hi0] using h0)
        rw [← Finset.insert_erase hi, normalized_insert hb hiT,
          reciprocalSum_insert i T hiT, Finset.card_insert_of_notMem hiT]
        push_cast
        have h₁ := ih T hTS (b + 1) (by omega)
        push_cast at h₁
        rw [show (b : ℚ) + 1 + T.card - 2 = b + T.card - 1 by ring] at h₁
        have h₂ := ih T hTS b hb
        rw [show (b : ℚ) + (T.card + 1) - 2 = b + T.card - 1 by ring, add_div]
        have hK : 0 ≤ (b : ℚ) + T.card := by positivity
        have hw : 0 ≤ (w i)⁻¹ := inv_nonneg.mpr (w_pos i).le
        have hh := div_le_div_of_nonneg_right h₂ hK
        have hstep := upper_step b T hb hT0
        have hlast := mul_le_mul_of_nonneg_left (hh.trans hstep) hw
        have hlast' : (w i)⁻¹ / ((b : ℚ) + T.card) * normalized b T ≤
            (w i)⁻¹ / max 1 ((b : ℚ) + T.card - 1) := by
          simpa only [div_mul_eq_mul_div, ← mul_div_assoc, mul_one] using hlast
        linarith

  let reciprocalTotal (N : ℕ) (S : Finset ℕ) : ℚ :=
    ∑ J ∈ S.powerset, ((N - J.card).factorial : ℚ) * ∏ i ∈ J, ((2 : ℚ) ^ (i + 1))⁻¹

  have row_reciprocalTotal (b : ℕ) (S : Finset ℕ) :
      (b.factorial : ℚ) * row (b + 1) S =
        (∏ i ∈ S, w i) * reciprocalTotal (b + S.card) S := by
    simp only [row, reciprocalTotal, Finset.mul_sum]
    refine Finset.sum_bij (fun I _ => S \ I) ?_ ?_ ?_ ?_
    · intro I hI
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro I hI J hJ heq
      have hi := Finset.mem_powerset.mp hI
      have hj := Finset.mem_powerset.mp hJ
      simpa only [Finset.sdiff_sdiff_eq_self hi, Finset.sdiff_sdiff_eq_self hj] using
        congrArg (fun X => S \ X) heq
    · intro J hJ
      have hj := Finset.mem_powerset.mp hJ
      exact ⟨S \ J, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hj⟩
    · intro I hI
      have hi := Finset.mem_powerset.mp hI
      have hcard : b + S.card - (S \ I).card = b + I.card := by
        rw [Finset.card_sdiff_of_subset hi]
        have := Finset.card_mono hi
        omega
      have hf : (b.factorial : ℚ) * ((b + 1).ascFactorial I.card : ℚ) =
          ((b + I.card).factorial : ℚ) := by exact_mod_cast Nat.factorial_mul_ascFactorial b I.card
      have hp : (∏ i ∈ S \ I, w i) ≠ 0 := (Finset.prod_pos fun i _ => w_pos i).ne'
      rw [hcard, ← mul_assoc, hf]
      have hwinv (i : ℕ) : ((2 : ℚ) ^ (i + 1))⁻¹ = (w i)⁻¹ := rfl
      simp_rw [hwinv, Finset.prod_inv_distrib]
      rw [← Finset.prod_sdiff (f := w) hi]
      field_simp [hp]

  have three_ascFactorial (k : ℕ) :
      (2 : ℚ) * ((3 : ℕ).ascFactorial k : ℚ) = ((k + 2).factorial : ℚ) := by
    have hf := Nat.factorial_mul_ascFactorial 2 k
    norm_num at hf
    exact_mod_cast (show 2 * (3 : ℕ).ascFactorial k = (k + 2).factorial by simpa [Nat.add_comm] using hf)

  have row_bounds (b : ℕ) (S : Finset ℕ) (hb : 0 < b) :
      leading b S ≤ row b S ∧ row b S < 2 * leading b S := by
    have hp := leading_pos hb S
    have hx := reciprocal_lt_one S
    have hnonneg := reciprocal_nonneg S
    have hbq : (1 : ℚ) ≤ b := by exact_mod_cast hb
    have hcard : (0 : ℚ) ≤ S.card := by positivity
    have hnlo := normalized_lower b S hb
    have hnhi := normalized_upper b S hb
    have hlo : (1 : ℚ) ≤ normalized b S := by
      have hfrac := div_nonneg hnonneg (show 0 ≤ (b : ℚ) + S.card - 1 by linarith)
      linarith
    have hhi : normalized b S < 2 := by
      have hmax : 1 ≤ max 1 ((b : ℚ) + S.card - 2) := le_max_left ..
      have hfrac : reciprocalSum S / max 1 ((b : ℚ) + S.card - 2) < 1 :=
        (div_lt_one (lt_of_lt_of_le zero_lt_one hmax)).mpr (hx.trans_le hmax)
      linarith
    unfold normalized at hlo hhi
    exact ⟨by simpa using (le_div_iff₀ hp).mp hlo, (div_lt_iff₀ hp).mp hhi⟩

  change reciprocalTotal S.card S = reciprocalTotal S.card T
  have heq : row 1 S = row 3 T := by
    simp only [row, w, Nat.one_ascFactorial]
    exact_mod_cast he
  let A := ∑ i ∈ S, (i + 1)
  let B := ∑ i ∈ T, (i + 1)
  let F : ℚ := (S.card.factorial : ℚ)
  have hPS : (∏ i ∈ S, w i) = (2 : ℚ)^A := by simp only [w, A, Finset.prod_pow_eq_pow_sum]
  have hPT : (∏ i ∈ T, w i) = (2 : ℚ)^B := by simp only [w, B, Finset.prod_pow_eq_pow_sum]
  have hLS : leading 1 S = F * (2 : ℚ)^A := by
    dsimp only [leading]
    rw [Nat.one_ascFactorial, hPS]
  have hLT : 2 * leading 3 T = F * (2 : ℚ)^B := by
    dsimp only [leading]
    rw [hPT, ← mul_assoc, three_ascFactorial, ← hc]
  have hF : 0 < F := by
    unfold F
    exact_mod_cast Nat.factorial_pos S.card
  obtain ⟨hS₁, hS₂⟩ := row_bounds 1 S (by decide)
  obtain ⟨hT₁, hT₂⟩ := row_bounds 3 T (by decide)
  have hab : A < B := by
    by_contra! hab
    have hpow : (2 : ℚ)^B ≤ (2 : ℚ)^A := pow_le_pow_right₀ (by norm_num) hab
    have hl : 2 * leading 3 T ≤ leading 1 S := by
      rw [hLT, hLS]
      exact mul_le_mul_of_nonneg_left hpow hF.le
    exact (not_lt_of_ge (hl.trans (hS₁.trans_eq heq))) hT₂
  have hba : B ≤ A + 1 := by
    by_contra! hba
    have hpow : (2 : ℚ)^(A+2) ≤ (2 : ℚ)^B := pow_le_pow_right₀ (by norm_num) (by omega)
    have hl : 2 * leading 1 S ≤ leading 3 T := by
      have h := mul_le_mul_of_nonneg_left hpow hF.le
      rw [pow_add] at h
      norm_num at h
      rw [hLS]
      linarith [hLT]
    exact (not_lt_of_ge (hl.trans (hT₁.trans_eq heq.symm))) hS₂
  have hB : B = A + 1 := by omega
  have hprod : (∏ i ∈ T, w i) = 2 * ∏ i ∈ S, w i := by
    rw [hPS, hPT, hB, pow_succ]
    ring
  have hs := row_reciprocalTotal 0 S
  norm_num at hs
  have ht := row_reciprocalTotal 2 T
  norm_num at ht
  rw [Nat.add_comm, ← hc, hprod, ← heq, hs] at ht
  have hp : (∏ i ∈ S, w i) ≠ 0 := (Finset.prod_pos fun i _ => w_pos i).ne'
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hp) (by simpa [mul_assoc] using ht)

end Leading

namespace LowBits

/-- In a collision the first differing index precedes every difference in the other direction by at least two. -/
theorem first_difference_gap (S T : Finset ℕ) (hS : S.Nonempty)
    (h : (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2 ^ (i + 1)) =
      ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)) :
    (∃ k ∈ S \ T, ∀ i ∈ T \ S, k + 2 ≤ i) ∨
      (∃ k ∈ T \ S, ∀ i ∈ S \ T, k + 2 ≤ i) := by
  let row (b : ℕ) (S : Finset ℕ) : ℕ :=
    ∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)

  have row_insert (b i : ℕ) {S : Finset ℕ} (hi : i ∉ S) :
      row b (insert i S) = row b S + b * 2 ^ (i + 1) * row (b + 1) S := by
    simp only [row, Finset.sum_powerset_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro I hI
    have hiI : i ∉ I := fun h => hi (Finset.mem_powerset.mp hI h)
    rw [Finset.card_insert_of_notMem hiI, Finset.prod_insert hiI,
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    ring

  have linear_mod (a b : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, a ≤ i) :
      row b S ≡ 1 + b * (∑ i ∈ S, 2 ^ (i + 1)) [MOD 2 ^ (a + 4)] := by
    induction S using Finset.induction_on generalizing b with
    | empty => simp [row]; rfl
    | @insert i S hi ih =>
      have hil : a ≤ i := hS i (Finset.mem_insert_self _ _)
      have hSl : ∀ j ∈ S, a ≤ j := fun j hj => hS j (Finset.mem_insert_of_mem hj)
      have hb : 2 ∣ b * (b + 1) := by
        rcases Nat.even_or_odd b with he | ho
        · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
        · have hd : 2 ∣ b + 1 := by obtain ⟨k, hk⟩ := ho; omega
          exact dvd_mul_of_dvd_right hd _
      obtain ⟨d, hd⟩ := hb
      have hdiv : 2 ^ (a + 4) ∣ b * 2 ^ (i + 1) * ((b + 1) * ∑ j ∈ S, 2 ^ (j + 1)) := by
        simp only [Finset.mul_sum]
        apply Finset.dvd_sum
        intro j hj
        have hjl := hSl j hj
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        refine dvd_trans (pow_dvd_pow 2 (show a + 4 ≤ (i + 1) + (j + 1) + 1 by omega)) ?_
        refine ⟨d, ?_⟩
        calc
          _ = (b * (b + 1)) * (2 ^ (i + 1) * 2 ^ (j + 1)) := by ring
          _ = 2 ^ ((i + 1) + (j + 1) + 1) * d := by rw [hd, pow_add, pow_add]; norm_num; ring
      have hterm : b * 2 ^ (i + 1) * row (b + 1) S ≡ b * 2 ^ (i + 1) [MOD 2 ^ (a + 4)] := by
        refine ((ih (b + 1) hSl).mul_left _).trans ?_
        rw [mul_add, mul_one]
        simpa using (Nat.ModEq.refl (b * 2 ^ (i + 1))).add (Nat.modEq_zero_iff_dvd.mpr hdiv)
      rw [row_insert b i hi, Finset.sum_insert hi]
      convert (ih b hSl).add hterm using 1; ring

  let mask (a : ℕ) (S : Finset ℕ) : ℕ :=
    (if a ∈ S then 1 else 0) + (if a + 1 ∈ S then 2 else 0) +
      (if a + 2 ∈ S then 4 else 0)

  have sum_mod (a : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, a ≤ i) :
      (∑ i ∈ S, 2 ^ (i + 1)) ≡ 2 ^ (a + 1) * mask a S [MOD 2 ^ (a + 4)] := by
    let digit (i : ℕ) : ℕ :=
      (if i = a then 1 else 0) + (if i = a + 1 then 2 else 0) +
        (if i = a + 2 then 4 else 0)
    have hsum : (∑ i ∈ S, digit i) = mask a S := by
      simp only [digit, mask, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [← hsum, Finset.mul_sum]
    apply Nat.ModEq.sum
    intro i hi
    have h := hS i hi
    by_cases h0 : i = a
    · subst i; simp [digit]; rfl
    by_cases h1 : i = a + 1
    · subst i
      simp [digit, pow_succ]; rfl
    by_cases h2 : i = a + 2
    · subst i
      have he : (2 : ℕ) ^ (a + 2 + 1) = 2 ^ (a + 1) * 4 := by
        rw [show a + 2 + 1 = a + 1 + 2 by omega, pow_add]
        rfl
      simp only [digit, h0, h1, if_false, if_true, zero_add, he]
      rfl
    simp only [digit, h0, h1, h2, if_false, add_zero, mul_zero]
    exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))

  have mask_compatibility (a : ℕ) (S T : Finset ℕ)
      (ha : a ∈ S ∨ a ∈ T) (hc : mask a S ≡ 3 * mask a T [MOD 8]) :
      a ∈ S ∧ a ∈ T ∧ ((a + 1 ∈ S ∧ a + 1 ∉ T) ∨ (a + 1 ∈ T ∧ a + 1 ∉ S)) ∧
        (a + 2 ∈ S ↔ a + 2 ∈ T) := by
    have finite : ∀ s0 t0 s1 t1 s2 t2 : Bool,
        (s0 = true ∨ t0 = true) →
        (((if s0 = true then 1 else 0) + (if s1 = true then 2 else 0) +
          (if s2 = true then 4 else 0)) ≡
          3 * ((if t0 = true then 1 else 0) + (if t1 = true then 2 else 0) +
            (if t2 = true then 4 else 0)) [MOD 8]) →
        s0 = true ∧ t0 = true ∧ ((s1 = true ∧ t1 ≠ true) ∨ (t1 = true ∧ s1 ≠ true)) ∧
          (s2 = true ↔ t2 = true) := by
      intro s0 t0 s1 t1 s2 t2
      cases s0 <;> cases t0 <;> cases s1 <;> cases t1 <;> cases s2 <;> cases t2 <;> decide
    have checked := finite (decide (a ∈ S)) (decide (a ∈ T))
      (decide (a + 1 ∈ S)) (decide (a + 1 ∈ T)) (decide (a + 2 ∈ S)) (decide (a + 2 ∈ T))
    simp only [ne_eq, decide_eq_true_eq] at checked
    exact checked ha hc
  have he : row 1 S = row 3 T := by simpa [row, Nat.one_ascFactorial] using h
  have hu : (S ∪ T).Nonempty := hS.mono Finset.subset_union_left
  let a := (S ∪ T).min' hu
  have ha : a ∈ S ∨ a ∈ T := Finset.mem_union.mp (Finset.min'_mem _ _)
  have hSl : ∀ i ∈ S, a ≤ i := fun i hi => Finset.min'_le _ _ (Finset.mem_union_left _ hi)
  have hTl : ∀ i ∈ T, a ≤ i := fun i hi => Finset.min'_le _ _ (Finset.mem_union_right _ hi)
  have hl (b : ℕ) (U : Finset ℕ) (hU : ∀ i ∈ U, a ≤ i) :
      row b U ≡ 1 + b * (2 ^ (a + 1) * mask a U) [MOD 2 ^ (a + 4)] :=
    (linear_mod a b U hU).trans ((Nat.ModEq.refl 1).add ((sum_mod a U hU).mul_left b))
  have hc := (hl 1 S hSl).symm.trans (he ▸ hl 3 T hTl)
  have hc' := Nat.ModEq.add_left_cancel' 1 hc
  rw [one_mul, mul_left_comm 3, show a + 4 = (a + 1) + 3 by omega, pow_add] at hc'
  have hmask : mask a S ≡ 3 * mask a T [MOD 8] :=
    Nat.ModEq.mul_left_cancel' (by positivity : (2 : ℕ) ^ (a + 1) ≠ 0) hc'
  obtain ⟨hs, ht, hb, hc₂⟩ := mask_compatibility a S T ha hmask
  rcases hb with ⟨hs₁, ht₁⟩ | ⟨ht₁, hs₁⟩
  · left
    refine ⟨a + 1, Finset.mem_sdiff.mpr ⟨hs₁, ht₁⟩, ?_⟩
    intro i hi
    obtain ⟨hiT, hiS⟩ := Finset.mem_sdiff.mp hi
    have hlower := hTl i hiT
    have h0 : i ≠ a := fun h => hiS (h ▸ hs)
    have h1 : i ≠ a + 1 := fun h => ht₁ (h ▸ hiT)
    have h2 : i ≠ a + 2 := fun h => hiS (h ▸ hc₂.mpr (h ▸ hiT))
    omega
  · right
    refine ⟨a + 1, Finset.mem_sdiff.mpr ⟨ht₁, hs₁⟩, ?_⟩
    intro i hi
    obtain ⟨hiS, hiT⟩ := Finset.mem_sdiff.mp hi
    have hlower := hSl i hiS
    have h0 : i ≠ a := fun h => hiT (h ▸ ht)
    have h1 : i ≠ a + 1 := fun h => hs₁ (h ▸ hiS)
    have h2 : i ≠ a + 2 := fun h => hiT (h ▸ hc₂.mp (h ▸ hiS))
    omega

end LowBits

namespace Reciprocal

set_option maxHeartbeats 1000000 in
theorem recipOrder {N k : ℕ} {A B : Finset ℕ} (hkA : k ∈ A) (hkB : k ∉ B)
    (htail : ∀ i ∈ B \ A, k + 2 ≤ i) :
    (∑ J ∈ B.powerset, ((N - J.card).factorial : ℚ) *
      ∏ i ∈ J, ((2 : ℚ) ^ (i + 1))⁻¹) <
    ∑ J ∈ A.powerset, ((N - J.card).factorial : ℚ) *
      ∏ i ∈ J, ((2 : ℚ) ^ (i + 1))⁻¹ := by
  let r (i : ℕ) : ℚ := ((2 : ℚ) ^ (i + 1))⁻¹

  let U (N : ℕ) (A : Finset ℕ) : ℚ :=
    ∑ J ∈ A.powerset, ((N - J.card).factorial : ℚ) * ∏ i ∈ J, r i

  have r_pos (i : ℕ) : 0 < r i := by unfold r; positivity

  have r_le_half (i : ℕ) : r i ≤ 1 / 2 := by
    unfold r
    rw [pow_succ, mul_inv_rev]
    have hpow : (1 : ℚ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hinv : ((2 : ℚ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
    linarith

  have range_sum (n : ℕ) :
      ∑ i ∈ Finset.range n, r i = 1 - ((2 : ℚ) ^ n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [r, pow_succ, mul_inv_rev]
      ring

  have sum_r_lt_one (D : Finset ℕ) : ∑ i ∈ D, r i < 1 := by
    obtain ⟨M, hM⟩ := D.bddAbove
    have hsub : D ⊆ Finset.range (M + 1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hM hi))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (r_pos i).le).trans_lt
      (by rw [range_sum]; have hp : (0 : ℚ) < ((2 : ℚ) ^ (M + 1))⁻¹ := by positivity
          linarith)

  have tail_sum_lt {k : ℕ} {D : Finset ℕ}
      (ht : ∀ i ∈ D, k + 2 ≤ i) : ∑ i ∈ D, r i < r k / 2 := by
    have hd : Disjoint D (Finset.range (k + 2)) := Finset.disjoint_left.mpr fun i hi hj =>
      (not_lt_of_ge (ht i hi)) (Finset.mem_range.mp hj)
    have h := sum_r_lt_one (D ∪ Finset.range (k + 2))
    rw [Finset.sum_union hd, range_sum] at h
    have hr : ((2 : ℚ) ^ (k + 2))⁻¹ = r k / 2 := by
      change ((2 : ℚ) ^ ((k + 1) + 1))⁻¹ = _
      rw [pow_succ, mul_inv_rev]
      dsimp only [r]
      ring
    rw [hr] at h
    linarith

  have tail_product_bound (D : Finset ℕ) :
      (1 - ∑ i ∈ D, r i) * ∏ i ∈ D, (1 + r i) ≤ 1 := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← mul_assoc]
      have hs : 0 ≤ ∑ j ∈ D, r j := Finset.sum_nonneg fun j _ => (r_pos j).le
      have hpos : 0 ≤ ∏ j ∈ D, (1 + r j) := Finset.prod_nonneg fun j _ => by
        linarith [r_pos j]
      have hh : (1 - (r i + ∑ j ∈ D, r j)) * (1 + r i) ≤ 1 - ∑ j ∈ D, r j := by
        nlinarith [mul_nonneg (r_pos i).le hs, sq_nonneg (r i)]
      exact (mul_le_mul_of_nonneg_right hh hpos).trans ih

  have tail_prod_lt {k : ℕ} {D : Finset ℕ} (ht : ∀ i ∈ D, k + 2 ≤ i) :
      ∏ i ∈ D, (1 + r i) - 1 < r k := by
    let s : ℚ := ∑ i ∈ D, r i
    let p : ℚ := ∏ i ∈ D, (1 + r i)
    change p - 1 < r k
    have hs : s < r k / 2 := tail_sum_lt ht
    have hhalf : s < 1 / 2 := by linarith [r_le_half k]
    have hbound : (1 - s) * p ≤ 1 := tail_product_bound D
    have haux : 1 < (1 - s) * (1 + r k) := by
      have h1 : 0 < r k / 2 - s := by linarith
      have h2 : 0 < r k * (1 / 2 - s) := mul_pos (r_pos k) (by linarith)
      nlinarith
    have hp : p < 1 + r k :=
      lt_of_mul_lt_mul_left (hbound.trans_lt haux) (by linarith)
    linarith

  have U_insert (N i : ℕ) {A : Finset ℕ} (hi : i ∉ A) :
      U N (insert i A) = U N A + r i * U (N - 1) A := by
    simp only [U, Finset.sum_powerset_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro J hJ
    have hiJ : i ∉ J := fun h => hi (Finset.mem_powerset.mp hJ h)
    rw [Finset.card_insert_of_notMem hiJ, Finset.prod_insert hiJ,
      show N - (J.card + 1) = N - 1 - J.card by omega]
    ring

  have U_mono (N : ℕ) {A B : Finset ℕ} (hAB : A ⊆ B) : U N A ≤ U N B :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hAB) fun J _ _ =>
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (r_pos i).le)

  have U_tail_lt {k : ℕ} {D : Finset ℕ} (ht : ∀ i ∈ D, k + 2 ≤ i) (N : ℕ) :
      U N D < U N {k} := by
    have he : ∅ ∈ D.powerset := Finset.mem_powerset.mpr (Finset.empty_subset D)
    have h₁ : U N D ≤ (N.factorial : ℚ) + ((N - 1).factorial : ℚ) *
        ((∏ i ∈ D, (1 + r i)) - 1) := by
      unfold U
      rw [Finset.prod_one_add, ← Finset.sum_erase_add _ _ he, ← Finset.sum_erase_add _ _ he]
      simp only [Finset.card_empty, Nat.sub_zero, Finset.prod_empty, mul_one, add_sub_cancel_right,
        Finset.mul_sum, add_comm (N.factorial : ℚ)]
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro J hJ
      have hJnon : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
      have hc : 0 < J.card := Finset.card_pos.mpr hJnon
      have hfact : (((N - J.card).factorial : ℕ) : ℚ) ≤ ((N - 1).factorial : ℚ) := by
        exact_mod_cast Nat.factorial_le (show N - J.card ≤ N - 1 by omega)
      exact mul_le_mul_of_nonneg_right hfact (Finset.prod_nonneg fun i _ => (r_pos i).le)
    have htail := tail_prod_lt ht
    have hfactpos : (0 : ℚ) < (N - 1).factorial := by exact_mod_cast Nat.factorial_pos (N - 1)
    have hempty (j : ℕ) : U j ∅ = (j.factorial : ℚ) := by simp [U]
    calc
      U N D ≤ (N.factorial : ℚ) + ((N - 1).factorial : ℚ) *
          ((∏ i ∈ D, (1 + r i)) - 1) := h₁
      _ < (N.factorial : ℚ) + ((N - 1).factorial : ℚ) * r k :=
        add_lt_add_right (mul_lt_mul_of_pos_left htail hfactpos) _
      _ = U N {k} := by
        change _ = U N (insert k ∅)
        rw [U_insert N k (by simp), hempty, hempty, mul_comm (r k)]

  have U_common_lt {k : ℕ} {D : Finset ℕ} (ht : ∀ i ∈ D, k + 2 ≤ i)
      (C : Finset ℕ) (hd : Disjoint C D) (hkC : k ∉ C) (N : ℕ) :
      U N (C ∪ D) < U N (insert k C) := by
    induction C using Finset.induction_on generalizing N with
    | empty => simpa using U_tail_lt ht N
    | @insert i C hi ih =>
      have hiD : i ∉ D := fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self ..) h
      have hCD : Disjoint C D := hd.mono_left (Finset.subset_insert i C)
      have hkC' : k ∉ C := fun h => hkC (Finset.mem_insert_of_mem h)
      have hik : i ≠ k := fun h => hkC (h ▸ Finset.mem_insert_self i C)
      rw [Finset.insert_union, Finset.insert_comm k i,
        U_insert N i (by simp [hi, hiD]), U_insert N i (by simp [hik, hi])]
      exact add_lt_add (ih hCD hkC' N) (mul_lt_mul_of_pos_left (ih hCD hkC' (N - 1)) (r_pos i))

  change U N B < U N A
  let C := A ∩ B
  let D := B \ A
  have hB : C ∪ D = B := by
    dsimp [C, D]
    rw [Finset.union_comm, Finset.inter_comm, Finset.sdiff_union_inter]
  have hd : Disjoint C D := Finset.disjoint_left.mpr fun i hi hj =>
    (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).1
  have hkC : k ∉ C := fun h => hkB (Finset.mem_inter.mp h).2
  have hsub : insert k C ⊆ A := Finset.insert_subset_iff.mpr ⟨hkA, Finset.inter_subset_left⟩
  have h := U_common_lt htail C hd hkC N
  rw [hB] at h
  exact h.trans_le (U_mono N hsub)

end Reciprocal

namespace Triples

/-- No ordinary support collides with an exceptional triple in this range. -/
theorem tripleRange (S : Finset ℕ) (a c : ℕ)
    (hmin : a + 2 ≤ c) (hmax : c ≤ 5 * a + 11) :
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2 ^ (i + 1)) ≠
      ∑ I ∈ ({a, a + 1, c} : Finset ℕ).powerset,
        (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1) := by
  let W (m : ℕ) (S : Finset ℕ) : ℕ :=
    ∑ I ∈ S.powerset, m.ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)
  have rowEmpty (m : ℕ) : W m (∅ : Finset ℕ) = 1 := by
    simp [W]

  have rowInsert (m : ℕ) {i : ℕ} {S : Finset ℕ} (hi : i ∉ S) :
      W m (insert i S) = W m S + m * 2 ^ (i + 1) * W (m + 1) S := by
    simp only [W, Finset.sum_powerset_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro I hI
    have hiI : i ∉ I := fun h => hi (Finset.mem_powerset.mp hI h)
    rw [Finset.card_insert_of_notMem hiI, Finset.prod_insert hiI,
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    ring

  have rowSingleton (m i : ℕ) : W m ({i} : Finset ℕ) = 1 + m * 2 ^ (i + 1) := by
    rw [show ({i} : Finset ℕ) = insert i ∅ by simp, rowInsert m (by simp), rowEmpty, rowEmpty,
      mul_one]

  have rowPair (m a b : ℕ) (hab : a ≠ b) :
      W m ({a, b} : Finset ℕ) =
        1 + m * 2 ^ (a + 1) + m * 2 ^ (b + 1) +
          (m + 1) * m * (2 ^ (a + 1) * 2 ^ (b + 1)) := by
    rw [rowInsert m (show a ∉ ({b} : Finset ℕ) by simpa using hab), rowSingleton, rowSingleton]
    ring

  have rowUnionAbove (m k : ℕ) (P R : Finset ℕ) (hdis : Disjoint P R)
      (habove : ∀ i ∈ R, k ≤ i) :
      ∃ n : ℕ, W m (P ∪ R) = W m P + 2 ^ (k + 1) * n := by
    induction R using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i R hi ih =>
        have hiP : i ∉ P := Finset.disjoint_left.mp hdis.symm (Finset.mem_insert_self _ _)
        obtain ⟨n, hn⟩ := ih (hdis.mono_right (Finset.subset_insert _ _))
          (fun j hj => habove j (Finset.mem_insert_of_mem hj))
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (habove i (Finset.mem_insert_self _ _))
        refine ⟨n + m * 2 ^ j * W (m + 1) (P ∪ R), ?_⟩
        rw [Finset.union_insert, rowInsert m (show i ∉ P ∪ R by simp [hiP, hi]), hn, hj,
          show k + j + 1 = (k + 1) + j by omega, pow_add]
        ring

  have rowAbove (m k : ℕ) {P S : Finset ℕ} (hPS : P ⊆ S)
      (habove : ∀ i ∈ S, i ∉ P → k ≤ i) :
      ∃ n : ℕ, W m S = W m P + 2 ^ (k + 1) * n := by
    obtain ⟨n, hn⟩ := rowUnionAbove m k P (S \ P) Finset.disjoint_sdiff (fun i hi => by
      obtain ⟨hiS, hiP⟩ := Finset.mem_sdiff.mp hi
      exact habove i hiS hiP)
    exact ⟨n, Finset.union_sdiff_of_subset hPS ▸ hn⟩

  have rowOdd (m : ℕ) (P : Finset ℕ) : W m P % 2 = 1 := by
    obtain ⟨n, hn⟩ := rowAbove m 0 (Finset.empty_subset P) (fun i _ _ => Nat.zero_le i)
    rw [rowEmpty m] at hn
    omega

  have leastAddition {P S : Finset ℕ} (hPS : P ⊆ S) (hne : P ≠ S) :
      ∃ i ∈ S, ∃ n : ℕ, W 1 S = W 1 P + 2 ^ (i + 1) * (W 2 P + 2 * n) := by
    have hdiff : (S \ P).Nonempty :=
      Finset.sdiff_nonempty.mpr (fun hSP => hne (Finset.Subset.antisymm hPS hSP))
    let i := (S \ P).min' hdiff
    obtain ⟨hiS, hiP⟩ := Finset.mem_sdiff.mp (Finset.min'_mem (S \ P) hdiff)
    have hAbove : ∀ j ∈ S, j ∉ insert i P → i + 1 ≤ j := by
      intro j hjS hj
      have hjP : j ∉ P := fun hp => hj (Finset.mem_insert_of_mem hp)
      have hne : j ≠ i := fun h => hj (by simp [h])
      have hle : i ≤ j := Finset.min'_le (S \ P) j (Finset.mem_sdiff.mpr ⟨hjS, hjP⟩)
      omega
    obtain ⟨n, hn⟩ := rowAbove 1 (i + 1) (Finset.insert_subset hiS hPS) hAbove
    refine ⟨i, hiS, n, ?_⟩
    rw [hn, rowInsert 1 hiP, pow_succ' 2 (i + 1)]
    ring

  have factorizationTwo (k u : ℕ) (hu : u % 2 = 1) :
      ((2 : ℕ) ^ k * u).factorization 2 = k := by
    rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ u by omega), add_zero]

  have forcedAddition {P S : Finset ℕ} (hPS : P ⊆ S) {k u : ℕ}
      (hu : u % 2 = 1) (hrow : W 1 S = W 1 P + 2 ^ (k + 1) * u) :
      k ∈ S ∧ W 2 P ≤ u := by
    have hne : P ≠ S := by
      intro h
      rw [h] at hrow
      have hpos : 0 < (2 : ℕ) ^ (k + 1) * u := Nat.mul_pos (by positivity) (by omega)
      omega
    obtain ⟨i, hi, n, hn⟩ := leastAddition hPS hne
    have hpower := Nat.add_left_cancel (hn.symm.trans hrow)
    have hoi : (W 2 P + 2 * n) % 2 = 1 := by have := rowOdd 2 P; omega
    have hik : i = k := by
      have hv := congrArg (fun t : ℕ => t.factorization 2) hpower
      rw [factorizationTwo _ _ hoi, factorizationTwo _ _ hu] at hv
      omega
    subst i
    have hcancel := mul_left_cancel₀ (by positivity : (2 : ℕ) ^ (k + 1) ≠ 0) hpower
    exact ⟨hi, by omega⟩
  have rowTriple (m a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      W m ({a, b, c} : Finset ℕ) =
        1 + m * (2 ^ (a + 1) + 2 ^ (b + 1) + 2 ^ (c + 1)) +
          m * (m + 1) * (2 ^ (a + 1) * 2 ^ (b + 1) +
            2 ^ (a + 1) * 2 ^ (c + 1) + 2 ^ (b + 1) * 2 ^ (c + 1)) +
          m * (m + 1) * (m + 2) * (2 ^ (a + 1) * 2 ^ (b + 1) * 2 ^ (c + 1)) := by
    rw [rowInsert m (show a ∉ ({b, c} : Finset ℕ) by simp [hab, hac]),
      rowPair m b c hbc, rowPair (m + 1) b c hbc]
    ring

  have forcedSubtract {P S : Finset ℕ} {k u d : ℕ} (hPS : P ⊆ S)
      (hu : (u + d) % 2 = 1)
      (hrow : W 1 S + 2 ^ (k + 1) * d = W 1 P + 2 ^ (k + 1) * u) :
      W 2 P + d ≤ u := by
    obtain ⟨n, hn⟩ := rowAbove 1 0 hPS (fun i _ _ => Nat.zero_le i)
    have hmul : 2 ^ (k + 1) * d ≤ (2 : ℕ) ^ (k + 1) * u := by omega
    have hd := Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hud : d + (u - d) = u := by omega
    have hprod : (2 : ℕ) ^ (k + 1) * u = 2 ^ (k + 1) * d + 2 ^ (k + 1) * (u - d) := by
      rw [← Nat.mul_add, hud]
    have hr : W 1 S = W 1 P + 2 ^ (k + 1) * (u - d) := by omega
    have h := (forcedAddition hPS (show (u - d) % 2 = 1 by omega) hr).2
    omega

  have wide (S : Finset ℕ) (a c : ℕ)
      (hmin : a + 4 ≤ c) (hmax : c + 1 ≤ 5 * (a + 1) + 7) :
      W 1 S ≠ W 3 ({a, a + 1, c} : Finset ℕ) := by
    intro he
    let x : ℕ := 2 ^ (a + 1)
    let z : ℕ := 2 ^ (c + 1)
    let K : ℕ := 2 * a + 4
    let L : ℕ := 3 * a + 6
    let Y : ℕ := 2 ^ (K + 1)
    let Z : ℕ := 2 ^ (L + 1)
    let D : ℕ := 3 + 36 * x + 120 * x ^ 2
    let C : ℕ := 1 + 18 * x + 48 * x ^ 2
    let A : ℕ := 1 + 18 * x + 64 * x ^ 2 + 432 * x ^ 3 + 1536 * x ^ 4
    have hxe : x % 2 = 0 := by simp [x, pow_succ]
    have hxp : 0 < x := by dsimp [x]; positivity
    have hK : a + 3 < K := by dsimp [K]; omega
    have hKL : K < L := by dsimp [K, L]; omega
    have hY : Y = 8 * x ^ 2 := by
      dsimp [Y, K]
      rw [show 2 * a + 4 + 1 = 3 + (a + 1) * 2 by omega, pow_add, pow_mul]
      norm_num [x]
    have hZ : Z = 16 * x ^ 3 := by
      dsimp [Z, L]
      rw [show 3 * a + 6 + 1 = 4 + (a + 1) * 3 by omega, pow_add, pow_mul]
      norm_num [x]
    have shift (b r : ℕ) : (2 : ℕ) ^ (b + r + 1) = 2 ^ (b + 1) * 2 ^ r := by
      rw [show b + r + 1 = (b + 1) + r by omega, pow_add]
    have h2x : (2 : ℕ) ^ (a + 1 + 1) = 2 * x := by rw [shift]; norm_num [x, mul_comm]
    have h8x : (2 : ℕ) ^ (a + 3 + 1) = 8 * x := by rw [shift]; norm_num [x, mul_comm]
    have hval : W 1 S = 1 + 9 * x + 24 * x ^ 2 + D * z := by
      rw [he, rowTriple 3 a (a + 1) c (by omega) (by omega) (by omega), h2x]
      change 1 + 3 * (x + 2 * x + z) + _ + _ = _
      dsimp [D]
      ring
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hmin
    have hz16 : z = 16 * x * 2 ^ r := by
      dsimp [z]
      rw [hr, shift, shift]
      norm_num [x]
      ring
    have hfirst : W 1 S = W 1 (∅ : Finset ℕ) + 2 ^ (a + 1) * (9 + 24 * x + 16 * (D * 2 ^ r)) := by
      rw [hval, rowEmpty, hz16]
      ring
    have ha := (forcedAddition (Finset.empty_subset S)
      (show (9 + 24 * x + 16 * (D * 2 ^ r)) % 2 = 1 by omega) hfirst).1
    have hsecond : W 1 S = W 1 ({a} : Finset ℕ) +
        2 ^ (a + 3 + 1) * (1 + 3 * x + 2 * (D * 2 ^ r)) := by
      rw [hval, hz16, rowSingleton, h8x]
      change 1 + 9 * x + 24 * x ^ 2 + D * (16 * x * 2 ^ r) =
        1 + 1 * x + 8 * x * (1 + 3 * x + 2 * (D * 2 ^ r))
      ring
    have ha3 := (forcedAddition (Finset.singleton_subset_iff.mpr ha)
      (show (1 + 3 * x + 2 * (D * 2 ^ r)) % 2 = 1 by omega) hsecond).1
    let P : Finset ℕ := {a, a + 3}
    have hP : P ⊆ S := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr ha3)
    have hPval1 : W 1 S = W 1 P + (Y + D * z) := by
      rw [hval, rowPair 1 a (a + 3) (by omega), h8x, hY]
      change 1 + 9 * x + 24 * x ^ 2 + D * z =
        1 + 1 * x + 1 * (8 * x) + (1 + 1) * 1 * (x * (8 * x)) + (8 * x ^ 2 + D * z)
      ring
    have hPval2 : W 2 P = C := by
      rw [rowPair 2 a (a + 3) (by omega), h8x]
      change 1 + 2 * x + 2 * (8 * x) + (2 + 1) * 2 * (x * (8 * x)) = C
      dsimp [C]
      ring
    have hDOdd : D % 2 = 1 := by dsimp [D]; omega
    rcases lt_trichotomy c K with hcK | hcK | hKc
    · obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show c + 1 ≤ K by omega)
      have hYz : Y = z * (2 * 2 ^ v) := by
        dsimp [Y, z]
        rw [hv, show c + 1 + v + 1 = c + (v + 1) + 1 by omega, shift, pow_succ' 2 v]
      have hthird : W 1 S = W 1 P + 2 ^ (c + 1) * (D + 2 * 2 ^ v) := by
        change W 1 S = W 1 P + z * (D + 2 * 2 ^ v)
        rw [hPval1, hYz]
        ring
      have hc := (forcedAddition hP (show (D + 2 * 2 ^ v) % 2 = 1 by omega) hthird).1
      have hPc : insert c P ⊆ S := Finset.insert_subset hc hP
      have hcP : c ∉ P := by simp only [P, Finset.mem_insert, Finset.mem_singleton]; omega
      have hClo : C ≤ W 2 (insert c P) := by rw [rowInsert 2 hcP, hPval2]; omega
      have hDiff : W 1 S = W 1 (insert c P) + (Y + (2 + 18 * x + 72 * x ^ 2) * z) := by
        rw [hPval1, rowInsert 1 hcP, hPval2]
        change W 1 P + (Y + D * z) =
          W 1 P + 1 * z * C + (Y + (2 + 18 * x + 72 * x ^ 2) * z)
        dsimp [D, C]
        ring
      cases v with
      | zero =>
          have hx4 : x = 4 * 2 ^ (a - 1) := by
            have ha1 : 1 ≤ a := by dsimp [K] at hv; omega
            dsimp [x]
            rw [show a + 1 = 2 + (a - 1) by omega, pow_add]
            norm_num
          have hZ4 : (2 : ℕ) ^ (c + 2 + 1) = 4 * z := by
            rw [shift]
            norm_num [z, mul_comm]
          let u := 1 + 18 * 2 ^ (a - 1) + 18 * x ^ 2
          have hu : u % 2 = 1 := by dsimp [u]; omega
          have hstop : W 1 S = W 1 (insert c P) + 2 ^ (c + 2 + 1) * u := by
            rw [hDiff, hYz, hZ4]
            have hh : Y + (2 + 18 * x + 72 * x ^ 2) * z = 4 * z * u := by
              rw [hYz]
              dsimp [u]
              nth_rw 1 [hx4]
              ring
            rw [← hh]
            rw [hYz]
          have hm := (forcedAddition hPc hu hstop).2
          have hbound : 18 * 2 ^ (a - 1) ≤ 18 * x := Nat.mul_le_mul_left _ (by omega)
          dsimp [C, u] at *
          have hx2 : 0 < x ^ 2 := by positivity
          omega
      | succ v =>
          have hq : 2 * 2 ^ v ≤ x := by
            rw [← pow_succ' 2]
            apply Nat.pow_le_pow_right (by decide)
            dsimp [K] at hv
            omega
          let u := 1 + 2 * 2 ^ v + 9 * x + 36 * x ^ 2
          have hu : u % 2 = 1 := by dsimp [u]; omega
          have hstop : W 1 S = W 1 (insert c P) + 2 ^ (c + 1 + 1) * u := by
            rw [hDiff, shift, hYz, pow_succ' 2]
            change W 1 (insert c P) + (z * (2 * (2 * 2 ^ v)) + (2 + 18 * x + 72 * x ^ 2) * z) =
              W 1 (insert c P) + (z * 2 ^ 1) * u
            dsimp [u]
            ring
          have hm := (forcedAddition hPc hu hstop).2
          dsimp [C, u] at *
          omega
    · have hzY : z = Y := by simp [z, Y, hcK]
      have hstop : W 1 S = W 1 P + 2 ^ (c + 2 + 1) * (1 + 9 * x + 30 * x ^ 2) := by
        rw [hPval1, shift]
        change W 1 P + (Y + D * z) = W 1 P + z * 2 ^ 2 * (1 + 9 * x + 30 * x ^ 2)
        rw [← hzY]
        dsimp [D]
        ring
      have hm := (forcedAddition hP (show (1 + 9 * x + 30 * x ^ 2) % 2 = 1 by omega) hstop).2
      rw [hPval2] at hm
      dsimp [C] at hm
      omega
    · obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show K + 1 ≤ c by omega)
      have hzY : z = Y * (2 * 2 ^ v) := by
        dsimp [z, Y]
        rw [hv, show K + 1 + v + 1 = K + (v + 1) + 1 by omega, shift, pow_succ' 2 v]
      have hthird : W 1 S = W 1 P + 2 ^ (K + 1) * (1 + 2 * (D * 2 ^ v)) := by
        change W 1 S = W 1 P + Y * (1 + 2 * (D * 2 ^ v))
        rw [hPval1, hzY]
        ring
      have hk := (forcedAddition hP (show (1 + 2 * (D * 2 ^ v)) % 2 = 1 by omega) hthird).1
      let Q := insert K P
      have hQ : Q ⊆ S := Finset.insert_subset hk hP
      have hkP : K ∉ P := by simp only [P, Finset.mem_insert, Finset.mem_singleton]; omega
      have hQval2 : W 2 Q = A := by
        rw [rowInsert 2 hkP, hPval2, rowPair 3 a (a + 3) (by omega), h8x]
        change C + 2 * Y * (1 + 3 * x + 3 * (8 * x) + (3 + 1) * 3 * (x * (8 * x))) = A
        rw [hY]
        dsimp [C, A]
        ring
      have hQval1 : W 1 S + Z * (9 + 24 * x) = W 1 Q + D * z := by
        rw [hPval1, rowInsert 1 hkP, hPval2, hZ]
        change W 1 P + (Y + D * z) + 16 * x ^ 3 * (9 + 24 * x) =
          W 1 P + 1 * Y * C + D * z
        rw [hY]
        dsimp [C]
        ring
      have hAD : D < A := by
        have hh : x ≤ x ^ 2 := by
          rw [pow_two]
          exact Nat.le_mul_of_pos_right _ hxp
        have hh' : x ^ 2 ≤ x ^ 3 := by
          rw [pow_succ]
          exact Nat.le_mul_of_pos_right _ hxp
        dsimp [A, D]
        omega
      rcases lt_trichotomy c L with hcL | hcL | hLc
      · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show c + 1 ≤ L by omega)
        have hZz : Z = z * (2 * 2 ^ w) := by
          dsimp [Z, z]
          rw [hw, show c + 1 + w + 1 = c + (w + 1) + 1 by omega, shift, pow_succ' 2 w]
        have hr' : W 1 S + 2 ^ (c + 1) * (2 * (2 ^ w * (9 + 24 * x))) =
            W 1 Q + 2 ^ (c + 1) * D := by
          rw [hZz] at hQval1
          change W 1 S + z * (2 * (2 ^ w * (9 + 24 * x))) = W 1 Q + z * D
          convert hQval1 using 1 <;> ring
        have hm := forcedSubtract hQ (show (D + 2 * (2 ^ w * (9 + 24 * x))) % 2 = 1 by omega) hr'
        rw [hQval2] at hm
        omega
      · have hzZ : z = Z := by simp [z, Z, hcL]
        have hr' : W 1 S + 2 ^ (c + 1 + 1) * 3 =
            W 1 Q + 2 ^ (c + 1 + 1) * (6 * x + 60 * x ^ 2) := by
          rw [shift]
          change W 1 S + z * 2 ^ 1 * 3 = W 1 Q + z * 2 ^ 1 * (6 * x + 60 * x ^ 2)
          rw [hzZ] at hQval1 ⊢
          have q : D * Z + Z * 2 ^ 1 * 3 =
              Z * (9 + 24 * x) + Z * 2 ^ 1 * (6 * x + 60 * x ^ 2) := by
            dsimp [D]
            ring
          omega
        have hm := forcedSubtract hQ (show (6 * x + 60 * x ^ 2 + 3) % 2 = 1 by omega) hr'
        rw [hQval2] at hm
        have hd : 6 * x + 60 * x ^ 2 ≤ D := by dsimp [D]; omega
        omega
      · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show L + 1 ≤ c by omega)
        have hzZ : z = Z * (2 * 2 ^ w) := by
          dsimp [z, Z]
          rw [hw, show L + 1 + w + 1 = L + (w + 1) + 1 by omega, shift, pow_succ' 2 w]
        have hr' : W 1 S + 2 ^ (L + 1) * (9 + 24 * x) =
            W 1 Q + 2 ^ (L + 1) * (2 * (D * 2 ^ w)) := by
          change W 1 S + Z * (9 + 24 * x) = W 1 Q + Z * (2 * (D * 2 ^ w))
          rw [hzZ] at hQval1
          convert hQval1 using 1
          ring
        have hm := forcedSubtract hQ (show (2 * (D * 2 ^ w) + (9 + 24 * x)) % 2 = 1 by omega) hr'
        rw [hQval2] at hm
        have hq : 2 * 2 ^ w ≤ Y := by
          rw [← pow_succ' 2]
          apply Nat.pow_le_pow_right (by decide)
          dsimp [K, L] at hw ⊢
          omega
        have hq' : 2 * (D * 2 ^ w) ≤ D * Y := by
          have hh := Nat.mul_le_mul_left D hq
          convert hh using 1
          ring
        have hq'' : D * Y < A := by
          rw [hY]
          dsimp [D, A]
          have hh : (3 + 36 * x + 120 * x ^ 2) * (8 * x ^ 2) =
              24 * x ^ 2 + 288 * x ^ 3 + 960 * x ^ 4 := by ring
          omega
        omega

  have gapThree (S : Finset ℕ) (a : ℕ) :
      W 1 S ≠ W 3 ({a, a + 1, a + 3} : Finset ℕ) := by
    intro he
    let x : ℕ := 2 ^ (a + 1)
    have shift (r : ℕ) : (2 : ℕ) ^ (a + r + 1) = 2 ^ r * x := by
      rw [show a + r + 1 = r + (a + 1) by omega, pow_add]
    have hval : W 1 S = 1 + 33 * x + 312 * x ^ 2 + 960 * x ^ 3 := by
      rw [he, rowTriple 3 a (a + 1) (a + 3) (by omega) (by omega) (by omega),
        shift 1, shift 3]
      change 1 + 3 * (x + 2 ^ 1 * x + 2 ^ 3 * x) + _ + _ = _
      ring
    have hfirst : W 1 S = W 1 (∅ : Finset ℕ) + 2 ^ (a + 1) * (33 + 312 * x + 960 * x ^ 2) := by
      rw [hval, rowEmpty]
      change 1 + 33 * x + 312 * x ^ 2 + 960 * x ^ 3 = 1 + x * (33 + 312 * x + 960 * x ^ 2)
      ring
    have ha := (forcedAddition (Finset.empty_subset S)
      (show (33 + 312 * x + 960 * x ^ 2) % 2 = 1 by omega) hfirst).1
    have hSa := Finset.singleton_subset_iff.mpr ha
    by_cases hlarge : 2 ≤ a
    · let y : ℕ := 2 ^ (a - 2)
      have hx8 : x = 8 * y := by
        dsimp [x, y]
        rw [show a + 1 = 3 + (a - 2) by omega, pow_add]
        norm_num
      have hsecond : W 1 S = W 1 ({a} : Finset ℕ) + 2 ^ (a + 5 + 1) * (1 + 78 * y + 30 * x ^ 2) := by
        rw [hval, rowSingleton, shift 5]
        change 1 + 33 * x + 312 * x ^ 2 + 960 * x ^ 3 =
          1 + 1 * x + 2 ^ 5 * x * (1 + 78 * y + 30 * x ^ 2)
        rw [hx8]
        ring
      have ha5 := (forcedAddition hSa (show (1 + 78 * y + 30 * x ^ 2) % 2 = 1 by omega) hsecond).1
      have hpair : ({a, a + 5} : Finset ℕ) ⊆ S :=
        Finset.insert_subset ha (Finset.singleton_subset_iff.mpr ha5)
      have h8sq : (2 : ℕ) ^ (2 * a + 4 + 1) = 8 * x ^ 2 := by
        rw [show 2 * a + 4 + 1 = 3 + (a + 1) * 2 by omega, pow_add, pow_mul]
        norm_num [x]
      have hthird : W 1 S = W 1 ({a, a + 5} : Finset ℕ) + 2 ^ (2 * a + 4 + 1) * (31 + 120 * x) := by
        rw [hval, rowPair 1 a (a + 5) (by omega), shift 5, h8sq]
        change 1 + 33 * x + 312 * x ^ 2 + 960 * x ^ 3 =
          1 + 1 * x + 1 * (2 ^ 5 * x) + (1 + 1) * 1 * (x * (2 ^ 5 * x)) + 8 * x ^ 2 * (31 + 120 * x)
        ring
      have hm := (forcedAddition hpair (show (31 + 120 * x) % 2 = 1 by omega) hthird).2
      have hW : W 2 ({a, a + 5} : Finset ℕ) = 1 + 66 * x + 192 * x ^ 2 := by
        rw [rowPair 2 a (a + 5) (by omega), shift 5]
        change 1 + 2 * x + 2 * (2 ^ 5 * x) + (2 + 1) * 2 * (x * (2 ^ 5 * x)) = _
        ring
      rw [hW] at hm
      have hxp : 0 < x := by dsimp [x]; positivity
      have hx2 : x ≤ x ^ 2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ hxp
      omega
    · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · have ht : W 1 S = 8995 := by
          norm_num [x] at hval
          exact hval
        have hs : W 1 S = W 1 ({0} : Finset ℕ) + 2 ^ (4 + 1) * 281 := by
          rw [ht, rowSingleton]
          norm_num
        have h4 := (forcedAddition hSa (show (281 : ℕ) % 2 = 1 by decide) hs).1
        have hp : ({0, 4} : Finset ℕ) ⊆ S :=
          Finset.insert_subset ha (Finset.singleton_subset_iff.mpr h4)
        have ht' : W 1 S = W 1 ({0, 4} : Finset ℕ) + 2 ^ (6 + 1) * 69 := by
          rw [ht, rowPair 1 0 4 (by decide)]
          norm_num
        have hm := (forcedAddition hp (show (69 : ℕ) % 2 = 1 by decide) ht').2
        rw [rowPair 2 0 4 (by decide)] at hm
        norm_num at hm
      · have ht : W 1 S = 66565 := by
          norm_num [x] at hval
          exact hval
        have hs : W 1 S = W 1 ({1} : Finset ℕ) + 2 ^ (9 + 1) * 65 := by
          rw [ht, rowSingleton]
          norm_num
        have h9 := (forcedAddition hSa (show (65 : ℕ) % 2 = 1 by decide) hs).1
        have hp : ({1, 9} : Finset ℕ) ⊆ S :=
          Finset.insert_subset ha (Finset.singleton_subset_iff.mpr h9)
        have ht' : W 1 S = W 1 ({1, 9} : Finset ℕ) + 2 ^ (12 + 1) * 7 := by
          rw [ht, rowPair 1 1 9 (by decide)]
          norm_num
        have hm := (forcedAddition hp (show (7 : ℕ) % 2 = 1 by decide) ht').2
        rw [rowPair 2 1 9 (by decide)] at hm
        norm_num at hm

  have consecutive (S : Finset ℕ) (a : ℕ) :
      W 1 S ≠ W 3 ({a, a + 1, a + 2} : Finset ℕ) := by
    intro he
    let x : ℕ := 2 ^ (a + 1)
    have hx : 2 ≤ x := by
      dsimp [x]
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ a := by positivity
      omega
    have hxe : x % 2 = 0 := by simp [x, pow_succ]
    have weightShift (j : ℕ) : (2 : ℕ) ^ (a + j + 1) = 2 ^ j * x := by
      rw [show a + j + 1 = j + (a + 1) by omega, pow_add]
    have h48 : (2 : ℕ) ^ (3 * a + 7 + 1) = 32 * x ^ 3 := by
      rw [show 3 * a + 7 + 1 = 5 + (a + 1) * 3 by omega, pow_add, pow_mul]
      norm_num [x]
    have hval : W 1 S = 1 + 21 * x + 168 * x ^ 2 + 480 * x ^ 3 := by
      rw [he, rowTriple 3 a (a + 1) (a + 2) (by omega) (by omega) (by omega),
        weightShift 1, weightShift 2]
      change 1 + 3 * (x + 2 ^ 1 * x + 2 ^ 2 * x) + _ + _ = _
      ring
    have hfirst : W 1 S = W 1 (∅ : Finset ℕ) + 2 ^ (a + 1) * (21 + 168 * x + 480 * x ^ 2) := by
      rw [hval, rowEmpty]
      change 1 + 21 * x + 168 * x ^ 2 + 480 * x ^ 3 = 1 + x * (21 + 168 * x + 480 * x ^ 2)
      ring
    have ha := (forcedAddition (Finset.empty_subset S)
      (show (21 + 168 * x + 480 * x ^ 2) % 2 = 1 by omega) hfirst).1
    have hsecond : W 1 S = W 1 ({a} : Finset ℕ) + 2 ^ (a + 2 + 1) * (5 + 42 * x + 120 * x ^ 2) := by
      rw [hval, rowSingleton, weightShift 2]
      change 1 + 21 * x + 168 * x ^ 2 + 480 * x ^ 3 = 1 + 1 * x + 2 ^ 2 * x * (5 + 42 * x + 120 * x ^ 2)
      ring
    have ha2 := (forcedAddition (Finset.singleton_subset_iff.mpr ha)
      (show (5 + 42 * x + 120 * x ^ 2) % 2 = 1 by omega) hsecond).1
    have hpair : ({a, a + 2} : Finset ℕ) ⊆ S :=
      Finset.insert_subset ha (Finset.singleton_subset_iff.mpr ha2)
    have hthird : W 1 S = W 1 ({a, a + 2} : Finset ℕ) +
        2 ^ (a + 4 + 1) * (1 + 10 * x + 30 * x ^ 2) := by
      rw [hval, rowPair 1 a (a + 2) (by omega), weightShift 2, weightShift 4]
      change 1 + 21 * x + 168 * x ^ 2 + 480 * x ^ 3 =
        1 + 1 * x + 1 * (2 ^ 2 * x) + (1 + 1) * 1 * (x * (2 ^ 2 * x)) +
          2 ^ 4 * x * (1 + 10 * x + 30 * x ^ 2)
      ring
    have ha4 := (forcedAddition hpair
      (show (1 + 10 * x + 30 * x ^ 2) % 2 = 1 by omega) hthird).1
    have htriple : ({a, a + 2, a + 4} : Finset ℕ) ⊆ S :=
      Finset.insert_subset ha (Finset.insert_subset ha2 (Finset.singleton_subset_iff.mpr ha4))
    have hv (m : ℕ) : W m ({a, a + 2, a + 4} : Finset ℕ) =
        1 + m * 21 * x + m * (m + 1) * 84 * x ^ 2 +
          m * (m + 1) * (m + 2) * 64 * x ^ 3 := by
      rw [rowTriple m a (a + 2) (a + 4) (by omega) (by omega) (by omega),
        weightShift 2, weightShift 4]
      change 1 + m * (x + 2 ^ 2 * x + 2 ^ 4 * x) + _ + _ = _
      ring
    have hfourth : W 1 S = W 1 ({a, a + 2, a + 4} : Finset ℕ) +
        2 ^ (3 * a + 7 + 1) * 3 := by
      rw [hval, hv, h48]
      ring
    have hsmall := (forcedAddition htriple
      (show (3 : ℕ) % 2 = 1 by decide) hfourth).2
    rw [hv] at hsmall
    omega

  simp only [← Nat.one_ascFactorial]
  change W 1 S ≠ W 3 ({a, a + 1, c} : Finset ℕ)
  by_cases htwo : c = a + 2
  · rw [htwo]
    exact consecutive S a
  by_cases hthree : c = a + 3
  · rw [hthree]
    exact gapThree S a
  exact wide S a c (by omega) (by omega)

end Triples

/-- The ordinary and exceptional indices cannot give the same magnitude
when their numbers of prime factors, counted with multiplicity, agree. -/
theorem no_equal_prime_factor_count_collision (S T : Finset ℕ)
    (hcard : S.card = T.card + 2) :
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, (2 : ℕ) ^ (i + 1)) ≠
      ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1) := by
  intro he
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  have hrec := Leading.reciprocalTotal_eq S T hcard he
  rcases LowBits.first_difference_gap S T hs he with ⟨k, hk, htail⟩ | ⟨k, hk, htail⟩
  · obtain ⟨hkS, hkT⟩ := Finset.mem_sdiff.mp hk
    exact (Reciprocal.recipOrder (N := S.card) hkS hkT htail).ne hrec.symm
  · obtain ⟨hkT, hkS⟩ := Finset.mem_sdiff.mp hk
    exact (Reciprocal.recipOrder (N := S.card) hkT hkS htail).ne hrec

/- The coefficient recurrence and index representation in this section
are adapted from RoaringRagnar's original A359795 reduction, PR 72405.
SPDX-License-Identifier: Apache-2.0 -/
namespace Index

open OMA.S_oeis_a359795 ArithmeticFunction
open OMA.R_oeis_a359795_R1 (odd_indices)
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

set_option maxHeartbeats 2400000 in
private theorem coefficientRec :
    ∃ c : ℕ → ℕ → ℤ, (∀ b, c b 1 = 1) ∧ (∀ m, 0 < m → c 1 m = a m) ∧
      (∀ p : ℕ, p.Prime → ∀ b m, ¬p ∣ m →
        c b (p*m) = -c b m - (b:ℤ)*2^(p.primeCounting-1)*c (b+1) m) ∧
      (∀ m, ¬2 ∣ m → c 1 (4*m) = c 3 m) := by
  let input : ArithmeticFunction (ℤ) :=
    ⟨fun n => if n=0 then 0 else (f n : ℤ), by simp⟩

  let invSeq : ArithmeticFunction (ℤ) :=
    ⟨fun n => if n=0 then 0 else (a n : ℤ), by simp⟩

  have inverse : input * invSeq = 1 := by
    ext n
    by_cases hn : n = 0
    · simp [hn]
    by_cases ho : n = 1
    · subst n
      have ha : a 1 = 1 := by rw [a, if_pos (by omega)]
      rw [ArithmeticFunction.mul_apply_one]; simp [input,invSeq,ha,f,A048675]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun x y => input x * invSeq y),
      ← Nat.cons_self_properDivisors hn, Finset.sum_cons]
    have ha : a n = -∑ d ∈ n.properDivisors, (f (n/d):ℤ)*a d := by
      rw [a,if_neg (by omega)]
      rw [← Finset.sum_attach n.properDivisors]
    have hh : (∑ d ∈ n.properDivisors, input (n/d) * invSeq d) =
        ∑ d ∈ n.properDivisors, (f (n/d):ℤ) * (a d:ℤ) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdd := Nat.mem_properDivisors.mp hd
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdd.1 (by omega)
      have hq : 0 < n/d := Nat.div_pos (by omega) hpos
      simp [input,invSeq,hpos.ne',hq.ne']
    rw [hh]
    simp only [input,invSeq,ArithmeticFunction.coe_mk, if_neg hn, Nat.div_self (by omega : 0 < n)]
    rw [ha]
    push_cast
    simp [f,A048675,ho]

  let z : (ArithmeticFunction ℤ) := (ArithmeticFunction.zeta : (ArithmeticFunction ℤ))

  /- Multiplication by the exponent of p in the index. This is a derivation for Dirichlet convolution. -/
  let D (p : ℕ) (x : (ArithmeticFunction ℤ)) : (ArithmeticFunction ℤ) :=
    ⟨fun n => (n.factorization p : ℤ) * x n, by simp⟩

  have Dprod (p : ℕ) (x y : (ArithmeticFunction ℤ)) : D p (x*y) = D p x*y + x*D p y := by
    ext n
    change (n.factorization p:ℤ)*(x*y) n = (D p x * y) n + (x*D p y) n
    rw [mul_apply,mul_apply,mul_apply,Finset.mul_sum,←Finset.sum_add_distrib]
    simp only [D,coe_mk]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ h
    obtain ⟨rfl,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
    rw [Nat.factorization_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), Finsupp.add_apply,
      Nat.cast_add]
    ring

  have Dsub (p : ℕ) (x y : (ArithmeticFunction ℤ)) : D p (x-y) = D p x-D p y := by
    rw [sub_eq_add_neg,sub_eq_add_neg]
    ext n; change (n.factorization p:ℤ)*(x n + -y n) = _ + -_
    exact mul_add _ _ _ |>.trans (by rw [mul_neg]; rfl)

  have Done (p : ℕ) : D p 1 = 0 := by
    ext n; by_cases h : n=1 <;> simp [D,one_apply,h]

  let atom (p : ℕ) (hp : p.Prime) : (ArithmeticFunction ℤ) :=
    ⟨fun n => if n=p then 1 else 0, by simp [hp.ne_zero.symm]⟩

  have atom_mul (p : ℕ) (hp : p.Prime) (x : (ArithmeticFunction ℤ)) (n : ℕ) :
      (atom p hp*x) n = if p ∣ n then x (n/p) else 0 := by
    by_cases hn : n=0
    · subst n; simp
    rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => atom p hp a*x b)]
    simp [atom, Nat.mem_divisors,hn]

  have Datom (p : ℕ) (hp : p.Prime) : D p (atom p hp) = atom p hp := by
    ext n; by_cases h : n=p <;> simp [D, atom,h,hp.factorization_self]

  let u (p : ℕ) (hp : p.Prime) : (ArithmeticFunction ℤ) := 1-atom p hp
  let w (p : ℕ) : ℤ := 2^(p.primeCounting-1)

  have subAt (x y : (ArithmeticFunction ℤ)) (n : ℕ) : (x-y) n = x n-y n := by simp [sub_eq_add_neg]
  have u_mul (p : ℕ) (hp : p.Prime) (x : (ArithmeticFunction ℤ)) (n : ℕ) :
      (u p hp*x) n = x n - (if p ∣ n then x (n/p) else 0) := by
    change ((1-atom p hp)*x) n = _
    rw [sub_mul,one_mul,subAt,atom_mul p hp]

  have input_shift (p : ℕ) (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
      input (p*n) = input n + w p := by
    have addw : A048675 (p*n) = A048675 p + A048675 n := by
      unfold A048675
      rw [Nat.factorization_mul hp.ne_zero hn, Finsupp.sum_add_index'] <;> intros <;> simp [add_mul]
    have wp : A048675 p = 2^(p.primeCounting-1) := by simp [A048675,hp.factorization]
    simp [input, f, mul_ne_zero hp.ne_zero hn, hn, addw, wp, w]
    ring

  have val_succ (p : ℕ) (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
      (p*n).factorization p = n.factorization p+1 := by
    simp [Nat.factorization_mul hp.ne_zero hn,hp.factorization_self,add_comm]

  have diff_z (p : ℕ) (hp : p.Prime) : D p (u p hp*z) = 0 := by
    ext n
    rw [show D p (u p hp*z) n = (n.factorization p:ℤ)*(u p hp*z) n from rfl, u_mul p hp]
    by_cases hn : n=0
    · subst n; simp
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm := right_ne_zero_of_mul hn
      simp [z,hn,hm,hp.pos]
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

  have smulAt (k : ℤ) (x : (ArithmeticFunction ℤ)) (n : ℕ) : ((k:(ArithmeticFunction ℤ))*x) n = k*x n := by
    let ev : (ArithmeticFunction ℤ) →+ ℤ := ⟨⟨fun v => v n, rfl⟩, fun _ _ => rfl⟩
    have h := map_zsmul ev k x
    simp only [zsmul_eq_mul,Int.cast_id] at h
    exact h

  have diff_input (p : ℕ) (hp : p.Prime) :
      u p hp * D p (u p hp*input) = (w p : (ArithmeticFunction ℤ))* (atom p hp*z) := by
    ext n
    rw [u_mul p hp, smulAt, atom_mul p hp]
    by_cases hn : n=0
    · subst n; simp
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm := right_ne_zero_of_mul hn
      simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp.pos,D,coe_mk]
      rw [u_mul p hp,u_mul p hp,input_shift p hp hm,val_succ p hp hm]
      simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp.pos,Nat.cast_add,Nat.cast_one]
      by_cases hmdiv : p ∣ m
      · obtain ⟨j,rfl⟩ := hmdiv
        have hj := right_ne_zero_of_mul hm
        simp [input_shift p hp hj, z,hm,hp.pos]; ring
      · simp [Nat.factorization_eq_zero_of_not_dvd hmdiv,hmdiv,z,hm]
    · simp [hd,D,Nat.factorization_eq_zero_of_not_dvd hd]

  let H : (ArithmeticFunction ℤ) := z*invSeq
  let C (b : ℕ) : (ArithmeticFunction ℤ) := μ * H^b

  have raised_z (p : ℕ) (hp : p.Prime) :
      u p hp ^ 2 * D p z = u p hp * atom p hp * z := by
    have h := diff_z p hp
    rw [Dprod, show D p (u p hp) = -atom p hp by simp [u,Dsub,Done,Datom]] at h
    linear_combination u p hp * h

  have raised_input (p : ℕ) (hp : p.Prime) :
      u p hp ^ 2 * D p input = u p hp * atom p hp * input + (w p:(ArithmeticFunction ℤ))*atom p hp*z := by
    have h := diff_input p hp
    rw [Dprod, show D p (u p hp) = -atom p hp by simp [u,Dsub,Done,Datom]] at h
    linear_combination h

  have Dinv (p : ℕ) : D p invSeq = -(invSeq^2*D p input) := by
    have h := congrArg (D p) inverse
    rw [Dprod,Done] at h
    linear_combination invSeq * h - D p invSeq * inverse

  have Dmu (p : ℕ) : D p (μ : (ArithmeticFunction ℤ)) = -((μ : (ArithmeticFunction ℤ))^2 * D p z) := by
    have e : z*(μ:(ArithmeticFunction ℤ))=1 := coe_zeta_mul_coe_moebius
    have h := congrArg (D p) e
    rw [Dprod,Done] at h
    linear_combination (μ:(ArithmeticFunction ℤ)) * h - D p (μ:(ArithmeticFunction ℤ)) * e

  have DH (p : ℕ) (hp : p.Prime) :
      u p hp ^ 2 * D p H = -(w p:(ArithmeticFunction ℤ))*atom p hp*H^2 := by
    unfold H; rw [Dprod,Dinv]
    linear_combination invSeq * raised_z p hp - z*invSeq^2 * raised_input p hp -
      u p hp*atom p hp*z*invSeq * inverse

  have Dpow (p : ℕ) (x : (ArithmeticFunction ℤ)) (k : ℕ) :
      D p (x^(k+1)) = (k+1:ℕ)*x^k*D p x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ _ (k+1), Dprod, ih,pow_succ]; push_cast; ring

  have DC (p : ℕ) (hp : p.Prime) (b : ℕ) :
      u p hp^2 * D p (C b) = -(u p hp*atom p hp*C b) - (b:(ArithmeticFunction ℤ))*(w p:(ArithmeticFunction ℤ))*atom p hp*C (b+1) := by
    have ez : z*(μ:(ArithmeticFunction ℤ))=1 := coe_zeta_mul_coe_moebius
    have em : u p hp^2 * D p (μ:(ArithmeticFunction ℤ)) = -(u p hp*atom p hp*(μ:(ArithmeticFunction ℤ))) := by
      rw [Dmu]
      linear_combination -(μ:(ArithmeticFunction ℤ))^2 * raised_z p hp - u p hp*atom p hp*(μ:(ArithmeticFunction ℤ)) * ez
    cases b with
    | zero => simpa [C] using em
    | succ k =>
      unfold C; rw [Dprod,Dpow]
      simp only [pow_succ]
      simp only [Nat.cast_succ]
      linear_combination H^k*H*em + (μ:(ArithmeticFunction ℤ))*((k:(ArithmeticFunction ℤ))+1)*H^k * DH p hp

  have C_one : C 1 = invSeq := by
    simp [C,H,← mul_assoc,z]

  have eval_DC (p : ℕ) (hp : p.Prime) (b n : ℕ) :
      (u p hp*(u p hp*D p (C b))) n =
        -(u p hp*(atom p hp*C b)) n - (b:ℤ)*w p*(atom p hp*C (b+1)) n := by
    have h := DC p hp b
    have hc : (b:(ArithmeticFunction ℤ))*(w p:(ArithmeticFunction ℤ)) = ((↑b*w p:ℤ):(ArithmeticFunction ℤ)) := by push_cast; rfl
    rw [pow_two,mul_assoc,mul_assoc (u p hp),hc,mul_assoc _ (atom p hp)] at h
    have hh := congrArg (fun v : (ArithmeticFunction ℤ) => v n) h
    change _ = -_ - _ at hh ⊢
    simpa only [subAt,ArithmeticFunction.neg_apply,smulAt] using hh

  have shifted (p : ℕ) (hp : p.Prime) (b : ℕ) {m : ℕ} (hm : ¬p ∣ m) :
      C b (p*m) = -C b m - (b:ℤ)*w p*C (b+1) m := by
    have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
    have hh := eval_DC p hp b (p*m)
    have hn : (p*m).factorization p = 1 := by
      simp [val_succ p hp hm0,Nat.factorization_eq_zero_of_not_dvd hm]
    simp_rw [u_mul,atom_mul] at hh
    simpa only [ dvd_mul_right, if_true,Nat.mul_div_cancel_left _ hp.pos,
      if_neg hm,D,coe_mk,hn,Nat.factorization_eq_zero_of_not_dvd hm,Nat.cast_zero,
      Nat.cast_one,zero_mul,one_mul,sub_zero] using hh

  have at_four (m : ℕ) (hm : ¬2 ∣ m) : C 1 (4*m) = C 3 m := by
    have hm0 : m ≠ 0 := by omega
    have v0 := Nat.factorization_eq_zero_of_not_dvd hm
    have v1 := val_succ 2 Nat.prime_two hm0
    have v2 := val_succ 2 Nat.prime_two (show 2*m ≠ 0 by omega)
    rw [v0] at v1
    rw [v1] at v2
    have h := eval_DC 2 Nat.prime_two 1 (2*(2*m))
    simp_rw [u_mul,atom_mul] at h
    have hx : w 2 = 1 := by decide
    simp only [dvd_mul_right,if_true, Nat.mul_div_cancel_left _ (by decide : 0<2),
      D,coe_mk,v0,v1,v2, hx] at h
    have h1 := shifted 2 Nat.prime_two 1 hm
    have h2 := shifted 2 Nat.prime_two 2 hm
    norm_num only [hx,Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,mul_one,sub_zero] at h h1 h2
    rw [show 4*m=2*(2*m) by omega]
    linarith

  have C_unit (b : ℕ) : C b 1 = 1 := by
    have hh : H 1 = 1 := by
      rw [show H 1 = z 1 * invSeq 1 from mul_apply_one]
      have h : a 1 = 1 := by rw [a,if_pos (by omega)]
      simp [z,invSeq,h]
    have hpow : (H^b) 1 = 1 := by
      induction b with
      | zero => simp
      | succ b ih => rw [pow_succ,mul_apply_one,ih,hh,one_mul]
    rw [show C b 1 = μ 1 * (H^b) 1 from mul_apply_one,hpow]
    simp
  refine ⟨fun b n => C b n,C_unit,?_,fun p hp b m hm => shifted p hp b hm,at_four⟩
  intro m hm
  change C 1 m = a m
  rw [C_one]; simp [invSeq,hm.ne']

private lemma splitIndex {n : ℕ} (hn : n ≠ 0) (h : Odd (a n)) :
    (¬2 ∣ n ∧ Squarefree n) ∨ ∃ k, n=4*k ∧ ¬2 ∣ k ∧ Squarefree k := by
  rcases (odd_indices n hn).mp h with h | ⟨⟨k,e⟩,hs⟩
  · exact Or.inl h
  · right
    rw [e, show 4*k/2 = 2*k by omega, Nat.squarefree_mul_iff] at hs
    exact ⟨k,e,Nat.prime_two.coprime_iff_not_dvd.mp hs.1,hs.2.2⟩



set_option maxHeartbeats 2400000 in
/-- At a fixed total number of prime factors, counted with
multiplicity, each odd value of A359795 appears at most once. -/
theorem eq_of_odd_value_and_equal_factor_count :
    ∀ ⦃i j : ℕ⦄, 0 < i → 0 < j →
      i.primeFactorsList.length = j.primeFactorsList.length →
      Odd (a i) → a i = a j → i = j := by
  obtain ⟨C,C_unit,ev,shifted,at_four⟩ := coefficientRec
  let W (f : ℕ → Bool) (n : ℕ) : ℕ → ℕ :=
    Nat.rec (fun _ => 1) (fun n prev b =>
      prev b + if f n then b * 2^(n+1) * prev (b+1) else 0) n
  have W0 (f : ℕ → Bool) (b : ℕ) : W f 0 b = 1 := rfl
  have Ws (f : ℕ → Bool) (n b : ℕ) : W f (n+1) b =
    W f n b + if f n then b*2^(n+1)*W f n (b+1) else 0 := rfl
  have Wodd (f : ℕ → Bool) (n b : ℕ) : Odd (W f n b) := by
    induction n generalizing b with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      rw [Ws]
      split
      · obtain ⟨x,hx⟩ := ih b
        refine ⟨x+b*2^n*W f n (b+1), ?_⟩
        rw [hx,pow_succ]; ring
      · simpa using ih b

  have prefixAgree (f g : ℕ → Bool) (n : ℕ) (h : ∀ i < n, f i = g i) (b : ℕ) :
      W f n b = W g n b := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      have eq := ih (fun i hi => h i (by omega))
      simp [Ws,h n (by omega),eq]

  have truncate (f : ℕ → Bool) (b k n : ℕ) (h : k ≤ n) :
      W f n b ≡ W f k b [MOD 2^(k+1)] := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [Ws]
      split
      · apply Nat.ModEq.trans _ ih
        have hd : 2^(k+1) ∣ (b*2^(n+1))*W f n (b+1) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _) _
        simpa using (Nat.ModEq.refl (W f n b)).add ((Nat.modEq_zero_iff_dvd).2 hd)
      · simpa using ih

  have same_family (b : ℕ) (hb : Odd b) (f g : ℕ → Bool) (N : ℕ)
      (he : W f N b = W g N b) : ∀ i < N, f i = g i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have eq (c : ℕ) := prefixAgree f g i (fun j hj => ih j hj (by omega)) c
      have hmod := (truncate f b (i+1) N (by omega)).symm
      rw [he] at hmod
      have hh := hmod.trans (truncate g b (i+1) N (by omega))
      rw [Ws,Ws,eq b,eq (b+1)] at hh
      by_contra hn
      have hdiv : ¬2^(i+1+1) ∣ b*2^(i+1)*W g i (b+1) := by
        rw [show b*2^(i+1)*W g i (b+1) = 2^(i+1)*(b*W g i (b+1)) by ring,
          pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)]
        exact (Nat.not_even_iff_odd.mpr (hb.mul (Wodd g i (b+1)))) ∘ even_iff_two_dvd.mpr
      cases hf : f i <;> cases hg : g i <;> simp [hf,hg] at hn hh
      all_goals exact hdiv hh

  let primeAt (i : ℕ) := Nat.nth Nat.Prime (i+1)
  have prime_primeAt (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime _
  have weight_primeAt (i : ℕ) : (2:ℤ)^((primeAt i).primeCounting-1) = 2^(i+1) := by
    have h := Nat.primeCounting'_nth_eq (i+1)
    change Nat.count Nat.Prime (primeAt i) = i+1 at h
    simp [Nat.primeCounting,Nat.primeCounting',Nat.count_succ,prime_primeAt,h]

  let M (f : ℕ → Bool) (N : ℕ) : ℕ :=
    ∏ i ∈ Finset.range N with f i, primeAt i

  have fresh (f : ℕ → Bool) (N : ℕ) : ¬primeAt N ∣ M f N := by
    intro hd
    obtain ⟨i,hi,hd'⟩ := ((prime_primeAt N).prime.dvd_finsetProd_iff _).mp hd
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have he := (Nat.prime_dvd_prime_iff_eq (prime_primeAt N) (prime_primeAt i)).mp hd'
    have e := Nat.nth_injective Nat.infinite_setOfPred_prime he
    omega

  let signRow (f : ℕ → Bool) (N : ℕ) : ℤ :=
    (-1)^((Finset.range N).filter (fun i => f i)).card

  have coeff_eq (f : ℕ → Bool) (N b : ℕ) :
      C b (M f N) = signRow f N * (Int.ofNat (W f N b)) := by
    induction N generalizing b with
    | zero => rw [show M f 0 = 1 by simp [M],C_unit]; simp [signRow,W0]
    | succ N ih =>
      have eM : M f (N+1) = if f N then primeAt N * M f N else M f N := by
        cases he : f N <;> simp [M,Finset.range_add_one,Finset.filter_insert,he]
      have es : signRow f (N+1) = if f N then -signRow f N else signRow f N := by
        cases he : f N <;> simp [signRow,Finset.range_add_one,Finset.filter_insert,he,pow_succ]
      rw [Ws,eM,es]
      cases he : f N with
      | false => simpa only [he,Bool.false_eq_true,if_false,add_zero] using ih b
      | true =>
        simp only [if_true]
        rw [shifted _ (prime_primeAt N) _ _ (fresh f N),ih,ih,weight_primeAt]
        simp only [Int.ofNat_eq_natCast]
        push_cast; ring

  let bits (f : ℕ → Bool) (N : ℕ) := (Finset.range N).filter (fun i => f i)
  let primeEmbedding : ℕ ↪ ℕ :=
    ⟨primeAt, fun _ _ h => Nat.succ.inj (Nat.nth_injective Nat.infinite_setOfPred_prime h)⟩
  have mapBits {n : ℕ} (hs : Squarefree n) (ho : ¬2 ∣ n) (N : ℕ) (hN : n ≤ N) :
      (bits (fun i => decide (primeAt i ∣ n)) N).map primeEmbedding = n.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨prime_primeAt i, of_decide_eq_true (Finset.mem_filter.mp hi).2, hs.ne_zero⟩
    · intro hp
      obtain ⟨hp', hpn, _⟩ := Nat.mem_primeFactors.mp hp
      let c := Nat.count Nat.Prime p
      have e : Nat.nth Nat.Prime c = p := Nat.nth_count hp'
      have hc : 0 < c := by
        by_contra! h
        have h0 : c = 0 := by omega
        rw [h0, Nat.nth_prime_zero_eq_two] at e
        exact ho (e ▸ hpn)
      have ep : primeAt (c - 1) = p := by simpa [primeAt, Nat.sub_add_cancel hc] using e
      have bound := Nat.add_two_le_nth_prime c
      rw [e] at bound
      have hpLe := Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hpn
      exact Finset.mem_map.mpr ⟨c - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simp [ep, hpn]⟩, ep⟩

  have represent {n : ℕ} (hs : Squarefree n) (ho : ¬2 ∣ n) (N : ℕ) (hN : n ≤ N) :
      M (fun i => decide (primeAt i ∣ n)) N = n := by
    change ∏ i ∈ bits (fun i => decide (primeAt i ∣ n)) N, primeEmbedding i = n
    calc
      _ = ∏ p ∈ (bits (fun i => decide (primeAt i ∣ n)) N).map primeEmbedding, p := by
        rw [Finset.prod_map]
      _ = n := (congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) (mapBits hs ho N hN)).trans
        (Nat.prod_primeFactors_of_squarefree hs)

  have cardBits {n : ℕ} (hs : Squarefree n) (ho : ¬2 ∣ n) (N : ℕ) (hN : n ≤ N) :
      (bits (fun i => decide (primeAt i ∣ n)) N).card = n.primeFactorsList.length := by
    rw [← Finset.card_map primeEmbedding, mapBits hs ho N hN, ← Nat.toFinset_factors]
    exact List.toFinset_card_of_nodup hs.nodup_primeFactorsList

  let total (b : ℕ) (S : Finset ℕ) : ℕ :=
    ∑ T ∈ S.powerset, b.ascFactorial T.card * ∏ i ∈ T, 2^(i+1)

  have Wsum (f : ℕ → Bool) (N b : ℕ) : W f N b = total b (bits f N) := by
    induction N generalizing b with
    | zero => simp [W0,total,bits]
    | succ N ih =>
      have hf : N ∉ bits f N := by simp [bits]
      have bs : bits f (N+1) = if f N then insert N (bits f N) else bits f N := by
        cases he : f N <;> simp [bits,Finset.range_add_one,Finset.filter_insert,he]
      rw [bs,Ws]
      cases he : f N with
      | false => simpa only [he,Bool.false_eq_true,if_false,add_zero] using ih b
      | true =>
        simp only [if_true,ih,total,Finset.sum_powerset_insert hf,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        have hnt : N ∉ t := fun h => hf (Finset.mem_powerset.mp ht h)
        rw [Finset.card_insert_of_notMem hnt,Finset.prod_insert hnt,Nat.ascFactorial_succ,←Nat.succ_ascFactorial]
        ring

  have Meq {f g : ℕ → Bool} {N b : ℕ} (hb : Odd b) (h : C b (M f N) = C b (M g N)) :
      M f N = M g N := by
    have e : W f N b = W g N b := by
      rw [coeff_eq,coeff_eq] at h
      have hn := congrArg Int.natAbs h
      simpa [signRow,Int.natAbs_mul,Int.natAbs_pow] using hn
    have agree := same_family b hb _ _ N e
    unfold M
    congr 1
    ext i
    by_cases hi : i<N
    · simp [hi,agree i hi]
    · simp [hi]

  have ordinary {m n : ℕ} (ms : Squarefree m) (mo : ¬2 ∣ m)
      (ns : Squarefree n) (no : ¬2 ∣ n) (b : ℕ) (hb : Odd b) (e : C b m = C b n) : m=n := by
    let N := max m n
    rw [←represent ms mo N (le_max_left ..), ←represent ns no N (le_max_right ..)] at e
    have he := Meq hb e
    simpa only [represent ms mo N (le_max_left ..),represent ns no N (le_max_right ..)] using he


  have cross {m n : ℕ} (ms : Squarefree m) (mo : ¬2 ∣ m)
      (ns : Squarefree n) (no : ¬2 ∣ n)
      (hcount : m.primeFactorsList.length = n.primeFactorsList.length + 2)
      (e : C 1 m = C 3 n) : False := by
    let N := max m n
    let f := fun i => decide (primeAt i ∣ m)
    let g := fun i => decide (primeAt i ∣ n)
    have hm : M f N = m := represent ms mo N (le_max_left ..)
    have hn : M g N = n := represent ns no N (le_max_right ..)
    rw [← hm, ← hn, coeff_eq, coeff_eq, Wsum, Wsum] at e
    change (-1:ℤ)^(bits f N).card * (Int.ofNat (total 1 (bits f N))) =
      (-1:ℤ)^(bits g N).card * (Int.ofNat (total 3 (bits g N))) at e
    have eqw : total 1 (bits f N) = total 3 (bits g N) := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs e
    have hcard : (bits f N).card = (bits g N).card + 2 := by
      change (bits (fun i => decide (primeAt i ∣ m)) N).card =
        (bits (fun i => decide (primeAt i ∣ n)) N).card + 2
      rwa [cardBits ms mo N (le_max_left ..), cardBits ns no N (le_max_right ..)]
    exact OMA.R_oeis_a359795_R1_H2_R2.no_equal_prime_factor_count_collision _ _ hcard (by simpa only [total, Nat.one_ascFactorial] using eqw)

  have countFour {m : ℕ} (hm : m ≠ 0) :
      (4 * m).primeFactorsList.length = m.primeFactorsList.length + 2 := by
    have h := (Nat.perm_primeFactorsList_mul (by decide : (4 : ℕ) ≠ 0) hm).length_eq
    simp at h
    omega

  intro i j hi hj hcount hodd eq
  have hodd' : Odd (a j) := eq ▸ hodd
  rw [← ev i hi, ← ev j hj] at eq
  rcases splitIndex hi.ne' hodd with h | ⟨k, rfl, hk, ks⟩
  · rcases splitIndex hj.ne' hodd' with g | ⟨t, rfl, ht, ts⟩
    · exact ordinary h.2 h.1 g.2 g.1 1 (by decide) eq
    · rw [at_four t ht] at eq
      exact False.elim (cross h.2 h.1 ts ht (hcount.trans (countFour ts.ne_zero)) eq)
  · rcases splitIndex hj.ne' hodd' with g | ⟨t, rfl, ht, ts⟩
    · rw [at_four k hk] at eq
      exact False.elim (cross g.2 g.1 ks hk (hcount.symm.trans (countFour ks.ne_zero)) eq.symm)
    · rw [at_four k hk, at_four t ht] at eq
      exact congrArg (4 * ·) (ordinary ks hk ts ht 3 (by decide) eq)

end Index

/-- The ordinary support has at most as many weights as the exceptional support. -/
def H1 : Prop :=
  ∀ S T : Finset ℕ, Odd S.card → Odd T.card → S.card ≤ T.card →
    (∀ a c : ℕ, a + 2 ≤ c → c ≤ 5 * a + 11 → T ≠ {a, a + 1, c}) →
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2 ^ (i + 1)) ≠
      ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)

/-- The ordinary support has at least four more weights. -/
def H2 : Prop :=
  ∀ S T : Finset ℕ, Odd S.card → Odd T.card → T.card + 4 ≤ S.card →
    (∀ a c : ℕ, a + 2 ≤ c → c ≤ 5 * a + 11 → T ≠ {a, a + 1, c}) →
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2 ^ (i + 1)) ≠
      ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)

theorem main : H1 → H2 → OMA.R_oeis_a359795_R1.H2 := by
  intro hsmall hlarge S T hS hT he
  have hout : ∀ a c : ℕ, a + 2 ≤ c → c ≤ 5 * a + 11 → T ≠ {a, a + 1, c} := by
    intro a c hac hmax ht
    subst T
    exact Triples.tripleRange S a c hac hmax he
  by_cases hle : S.card ≤ T.card
  · exact hsmall S T hS hT hle hout he
  have hgap : S.card ≠ T.card + 2 :=
    fun h => no_equal_prime_factor_count_collision S T h he
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := hT
  exact hlarge S T ⟨s, hs⟩ ⟨t, ht⟩ (by omega) hout he

end OMA.R_oeis_a359795_R1_H2_R2
