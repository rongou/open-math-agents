import OMAReductions.R_oeis_a301587_R1

/-!
An elementary counting proof for the large prime-power
factor contribution in the reduction of A301587.

Reduction credit: @perturbedmuffin.
Original proof of the counting estimate.
License: Apache-2.0.
-/

open Finset Filter
open scoped BigOperators

namespace A301587LargeFactor

private theorem exponent_exists (Y i : ℕ) :
    ∃ e : ℕ, 0 < e ∧ Y < (i + 2) ^ e * (i + 1) := by
  refine ⟨Y + 1, by omega, ?_⟩
  have h₁ : Y + 1 < 2 ^ (Y + 1) :=
    Nat.lt_two_pow_self (n := Y + 1)
  have h₂ : 2 ^ (Y + 1) ≤ (i + 2) ^ (Y + 1) :=
    Nat.pow_le_pow_left (by omega) _
  have h₃ :
      (i + 2) ^ (Y + 1) ≤
        (i + 2) ^ (Y + 1) * (i + 1) := by
    calc
      (i + 2) ^ (Y + 1) =
          (i + 2) ^ (Y + 1) * 1 := by simp
      _ ≤ (i + 2) ^ (Y + 1) * (i + 1) :=
        Nat.mul_le_mul_left _ (by omega)
  omega

private def cutExp (Y i : ℕ) : ℕ :=
  Nat.find (exponent_exists Y i)

private def cutMod (Y i : ℕ) : ℕ :=
  (i + 2) ^ cutExp Y i * (i + 1)

private theorem cut_spec (Y i : ℕ) :
    0 < cutExp Y i ∧ Y < cutMod Y i := by
  exact Nat.find_spec (exponent_exists Y i)

private theorem cut_pos (Y i : ℕ) :
    0 < cutMod Y i := by
  have h := (cut_spec Y i).2
  omega

private theorem base_mul_le (i e : ℕ) (he : 0 < e) :
    (i + 2) * (i + 1) ≤ (i + 2) ^ e * (i + 1) := by
  have h :
      (i + 2) ^ 1 ≤ (i + 2) ^ e :=
    Nat.pow_le_pow_right
      (by omega : 0 < i + 2)
      (by omega : 1 ≤ e)
  have h' : i + 2 ≤ (i + 2) ^ e := by
    simpa only [pow_one] using h
  exact Nat.mul_le_mul_right _ h'

private theorem cut_base_le (Y i : ℕ) :
    (i + 2) * (i + 1) ≤ cutMod Y i := by
  exact base_mul_le i (cutExp Y i) (cut_spec Y i).1

private theorem cut_dvd (Y i e : ℕ)
    (he : 0 < e)
    (hY : Y < (i + 2) ^ e * (i + 1)) :
    cutMod Y i ∣ (i + 2) ^ e * (i + 1) := by
  have hle : cutExp Y i ≤ e :=
    Nat.find_min' (exponent_exists Y i) ⟨he, hY⟩
  have hd :
      (i + 2) ^ cutExp Y i ∣ (i + 2) ^ e :=
    pow_dvd_pow _ hle
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  unfold cutMod
  rw [hk]
  ac_rfl

private theorem mul_sub_le (m X p : ℕ)
    (hp : p ≤ 2 * X) :
    m * (p - 1) ≤ 2 * m * X := by
  calc
    m * (p - 1) ≤ m * (2 * X) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 2 * m * X := by ring

private theorem fiber_card
    (m X d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    ((Finset.Icc 2 (2 * X)).filter
      (fun p => d ∣ m * (p - 1))).card ≤
        2 * m * X / d := by
  classical
  let T := (Finset.Icc 2 (2 * X)).filter
    (fun p => d ∣ m * (p - 1))
  let U := Finset.Icc 1 (2 * m * X / d)
  have hcard : T.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn
      (fun p : ℕ => m * (p - 1) / d)
    · intro p hp
      change p ∈ T at hp
      have hp' :
          p ∈ Finset.Icc 2 (2 * X) ∧
            d ∣ m * (p - 1) :=
        Finset.mem_filter.mp hp
      obtain ⟨hp₂, hpX⟩ := Finset.mem_Icc.mp hp'.1
      have hpos : 0 < m * (p - 1) :=
        Nat.mul_pos hm (by omega)
      have hdle : d ≤ m * (p - 1) :=
        Nat.le_of_dvd hpos hp'.2
      have hlo : 1 ≤ m * (p - 1) / d := by
        apply (Nat.le_div_iff_mul_le hd).2
        simpa only [one_mul] using hdle
      have hhi :
          m * (p - 1) / d ≤ 2 * m * X / d := by
        apply (Nat.le_div_iff_mul_le hd).2
        rw [Nat.div_mul_cancel hp'.2]
        exact mul_sub_le m X p hpX
      change m * (p - 1) / d ∈ U
      exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    · intro a ha b hb hab
      change a ∈ T at ha
      change b ∈ T at hb
      have ha' :
          a ∈ Finset.Icc 2 (2 * X) ∧
            d ∣ m * (a - 1) :=
        Finset.mem_filter.mp ha
      have hb' :
          b ∈ Finset.Icc 2 (2 * X) ∧
            d ∣ m * (b - 1) :=
        Finset.mem_filter.mp hb
      have ha₂ := (Finset.mem_Icc.mp ha'.1).1
      have hb₂ := (Finset.mem_Icc.mp hb'.1).1
      change m * (a - 1) / d =
        m * (b - 1) / d at hab
      have hmul : m * (a - 1) = m * (b - 1) := by
        calc
          m * (a - 1) =
              (m * (a - 1) / d) * d :=
            (Nat.div_mul_cancel ha'.2).symm
          _ = (m * (b - 1) / d) * d := by rw [hab]
          _ = m * (b - 1) :=
            Nat.div_mul_cancel hb'.2
      have hsub : a - 1 = b - 1 :=
        Nat.eq_of_mul_eq_mul_left hm hmul
      omega
  simpa [T, U] using hcard

private theorem denominator_bound
    (Y K i : ℕ) (hKY : K ^ 2 ≤ Y) :
    (K + i) * (K + i + 1) ≤ 4 * cutMod Y i := by
  have hcutY : Y < cutMod Y i := (cut_spec Y i).2
  have hcutbase := cut_base_le Y i
  by_cases hi : i + 2 ≤ K
  · calc
      (K + i) * (K + i + 1) ≤
          (2 * K) * (2 * K) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * K ^ 2 := by ring
      _ ≤ 4 * cutMod Y i :=
        Nat.mul_le_mul_left _ (hKY.trans hcutY.le)
  · have hi' : K ≤ i + 1 := by omega
    calc
      (K + i) * (K + i + 1) ≤
          (2 * (i + 1)) * (2 * (i + 2)) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * ((i + 2) * (i + 1)) := by ring
      _ ≤ 4 * cutMod Y i :=
        Nat.mul_le_mul_left _ hcutbase

private theorem term_bound
    (Y K N i : ℕ)
    (hK : 0 < K) (hKY : K ^ 2 ≤ Y) :
    ((N / cutMod Y i : ℕ) : ℝ) ≤
      4 * (N : ℝ) *
        (1 / ((K : ℝ) + (i : ℝ)) -
          1 / ((K : ℝ) + (i : ℝ) + 1)) := by
  let D := cutMod Y i
  have hD : 0 < D := cut_pos Y i
  have hDR : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast hD
  have hKR : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast hK
  have ha : 0 < (K : ℝ) + (i : ℝ) := by positivity
  have hb : 0 < (K : ℝ) + (i : ℝ) + 1 := by positivity
  have hab :
      0 < ((K : ℝ) + (i : ℝ)) *
        ((K : ℝ) + (i : ℝ) + 1) :=
    mul_pos ha hb
  have hden :
      ((K : ℝ) + (i : ℝ)) *
        ((K : ℝ) + (i : ℝ) + 1) ≤
          4 * (D : ℝ) := by
    have hh :
        (K + i) * (K + i + 1) ≤ 4 * D :=
      denominator_bound Y K i hKY
    exact_mod_cast hh
  have hdiv :
      ((N / D : ℕ) : ℝ) ≤
        (N : ℝ) / (D : ℝ) := by
    apply (le_div_iff₀ hDR).2
    exact_mod_cast Nat.div_mul_le_self N D
  change ((N / D : ℕ) : ℝ) ≤ _
  calc
    ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / (D : ℝ) :=
      hdiv
    _ ≤ 4 * (N : ℝ) /
        (((K : ℝ) + (i : ℝ)) *
          ((K : ℝ) + (i : ℝ) + 1)) := by
      apply (div_le_div_iff₀ hDR hab).2
      calc
        (N : ℝ) *
            (((K : ℝ) + (i : ℝ)) *
              ((K : ℝ) + (i : ℝ) + 1)) ≤
            (N : ℝ) * (4 * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        _ = 4 * (N : ℝ) * (D : ℝ) := by ring
    _ = 4 * (N : ℝ) *
        (1 / ((K : ℝ) + (i : ℝ)) -
          1 / ((K : ℝ) + (i : ℝ) + 1)) := by
      field_simp [ha.ne', hb.ne'] <;> ring

private theorem telescope (K N : ℕ) :
    (∑ i ∈ Finset.range N,
      (1 / ((K : ℝ) + (i : ℝ)) -
        1 / ((K : ℝ) + (i : ℝ) + 1))) =
      1 / (K : ℝ) -
        1 / ((K : ℝ) + (N : ℝ)) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.cast_succ, ← add_assoc] <;> ring

set_option maxHeartbeats 1200000 in
private theorem count_bad
    (m X Y K : ℕ)
    (hm : 0 < m)
    (hK : 0 < K)
    (hKY : K ^ 2 ≤ Y)
    (B : Finset ℕ)
    (hB : ∀ p ∈ B,
      2 ≤ p ∧ p ≤ 2 * X ∧
        ∃ q e : ℕ,
          2 ≤ q ∧ 0 < e ∧
            Y < q ^ e * (q - 1) ∧
              q ^ e * (q - 1) ∣ m * (p - 1)) :
    (B.card : ℝ) ≤
      4 * ((2 * m * X : ℕ) : ℝ) / (K : ℝ) := by
  classical
  let N := 2 * m * X
  let T := fun i : ℕ =>
    (Finset.Icc 2 (2 * X)).filter
      (fun p => cutMod Y i ∣ m * (p - 1))
  have hsubset :
      B ⊆ (Finset.range N).biUnion T := by
    intro p hp
    obtain ⟨hp₂, hpX, q, e, hq, he, hlarge, hdvd⟩ :=
      hB p hp
    obtain ⟨i, hi⟩ : ∃ i : ℕ, q = i + 2 :=
      ⟨q - 2, by omega⟩
    subst q
    have hlarge' :
        Y < (i + 2) ^ e * (i + 1) := by
      have hh : i + 2 - 1 = i + 1 := by omega
      simpa only [hh] using hlarge
    have hdvd' :
        (i + 2) ^ e * (i + 1) ∣ m * (p - 1) := by
      have hh : i + 2 - 1 = i + 1 := by omega
      simpa only [hh] using hdvd
    have hp_pos : 0 < m * (p - 1) :=
      Nat.mul_pos hm (by omega)
    have hiN : i + 2 ≤ N := by
      calc
        i + 2 ≤ (i + 2) * (i + 1) := by
          simpa only [mul_one] using
            Nat.mul_le_mul_left (i + 2)
              (show 1 ≤ i + 1 by omega)
        _ ≤ (i + 2) ^ e * (i + 1) :=
          base_mul_le i e he
        _ ≤ m * (p - 1) :=
          Nat.le_of_dvd hp_pos hdvd'
        _ ≤ N := mul_sub_le m X p hpX
    have hc : cutMod Y i ∣ m * (p - 1) :=
      (cut_dvd Y i e he hlarge').trans hdvd'
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    change p ∈
      (Finset.Icc 2 (2 * X)).filter
        (fun p => cutMod Y i ∣ m * (p - 1))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp₂, hpX⟩, hc⟩
  have hcard :
      B.card ≤ ∑ i ∈ Finset.range N, (T i).card :=
    (Finset.card_le_card hsubset).trans
      Finset.card_biUnion_le
  have hT (i : ℕ) : (T i).card ≤ N / cutMod Y i :=
    fiber_card m X (cutMod Y i) hm (cut_pos Y i)
  have hKR : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast hK
  change (B.card : ℝ) ≤
    4 * (N : ℝ) / (K : ℝ)
  calc
    (B.card : ℝ) ≤
        ((∑ i ∈ Finset.range N, (T i).card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    _ = ∑ i ∈ Finset.range N, ((T i).card : ℝ) := by
      simp only [Nat.cast_sum]
    _ ≤ ∑ i ∈ Finset.range N,
        4 * (N : ℝ) *
          (1 / ((K : ℝ) + (i : ℝ)) -
            1 / ((K : ℝ) + (i : ℝ) + 1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hh :
          ((T i).card : ℝ) ≤
            ((N / cutMod Y i : ℕ) : ℝ) := by
        exact_mod_cast hT i
      exact hh.trans (term_bound Y K N i hK hKY)
    _ = 4 * (N : ℝ) *
        (1 / (K : ℝ) -
          1 / ((K : ℝ) + (N : ℝ))) := by
      rw [← Finset.mul_sum, telescope]
    _ ≤ 4 * (N : ℝ) * (1 / (K : ℝ)) := by
      apply mul_le_mul_of_nonneg_left
      · exact sub_le_self _ (by positivity)
      · positivity
    _ = 4 * (N : ℝ) / (K : ℝ) := by ring

private theorem log_bound_eventually
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, ∀ z : ℝ, A ≤ z → 0 < z →
      Real.log z ≤ δ * z := by
  obtain ⟨A, hA⟩ :=
    Filter.eventually_atTop.1
      (Real.isLittleO_log_id_atTop.bound hδ)
  refine ⟨A, ?_⟩
  intro z hz hzpos
  have hh := hA z hz
  have hh' : |Real.log z| ≤ δ * |z| := by
    simpa only [Real.norm_eq_abs, id_eq] using hh
  rw [abs_of_pos hzpos] at hh'
  exact (le_abs_self _).trans hh'

set_option maxHeartbeats 1200000 in
theorem main_estimate :
    OMA.R_oeis_a301587_R1.H3 := by
  classical
  unfold OMA.R_oeis_a301587_R1.H3
  intro m hm ε hε
  have hmR : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast hm
  let δ : ℝ :=
    ε / (32 * (m : ℝ) * ((m : ℝ) + 3))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδeq :
      δ * (32 * (m : ℝ) * ((m : ℝ) + 3)) = ε := by
    dsimp [δ]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨A, hA⟩ := log_bound_eventually δ hδ
  obtain ⟨L, hL⟩ := exists_nat_gt A
  refine ⟨(L + 2) ^ 2, ?_⟩
  intro Y hY
  dsimp only
  let K := Nat.sqrt Y
  let X := Y ^ (m + 3)
  have hLK : L + 2 ≤ K :=
    Nat.le_sqrt'.2 hY
  have hK : 0 < K := by omega
  have hKY : K ^ 2 ≤ Y := Nat.sqrt_le' Y
  have hYsq : Y < (K + 1) ^ 2 :=
    Nat.lt_succ_sqrt' Y
  have hY₄ : 4 ≤ Y := by
    have hh : (2 : ℕ) ^ 2 ≤ (L + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hh' : 4 ≤ (L + 2) ^ 2 := by
      norm_num at hh
      exact hh
    exact hh'.trans hY
  have hYX : Y ≤ X := by
    have hh : Y ^ 1 ≤ Y ^ (m + 3) :=
      Nat.pow_le_pow_right
        (by omega : 0 < Y)
        (by omega : 1 ≤ m + 3)
    simpa only [pow_one, X] using hh
  have hXgt : 1 < X := by omega
  have hKR : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast hK
  have hKR₁ : (1 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (show 1 ≤ K by omega)
  have hAK : A ≤ (K : ℝ) + 1 := by
    have hh : (L : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (show L ≤ K by omega)
    linarith
  have hlogK :
      Real.log ((K : ℝ) + 1) ≤
        δ * ((K : ℝ) + 1) :=
    hA _ hAK (by positivity)
  have hYR : (0 : ℝ) < (Y : ℝ) := by
    exact_mod_cast (show 0 < Y by omega)
  have hYsqR :
      (Y : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by
    exact_mod_cast hYsq.le
  have hlogY :
      Real.log (Y : ℝ) ≤
        2 * Real.log ((K : ℝ) + 1) := by
    calc
      Real.log (Y : ℝ) ≤
          Real.log (((K : ℝ) + 1) ^ 2) :=
        Real.log_le_log hYR hYsqR
      _ = 2 * Real.log ((K : ℝ) + 1) := by
        rw [Real.log_pow]
        norm_num
  have hlogX :
      Real.log (X : ℝ) =
        ((m : ℝ) + 3) * Real.log (Y : ℝ) := by
    simp [X, Real.log_pow, Nat.cast_add]
  have hlogXpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast hXgt)
  have hKtwo : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
    linarith
  have hlogK' :
      Real.log ((K : ℝ) + 1) ≤
        δ * (2 * (K : ℝ)) :=
    hlogK.trans
      (mul_le_mul_of_nonneg_left hKtwo hδ.le)
  have hlogBound :
      Real.log (X : ℝ) ≤
        4 * δ * ((m : ℝ) + 3) * (K : ℝ) := by
    calc
      Real.log (X : ℝ) =
          ((m : ℝ) + 3) * Real.log (Y : ℝ) :=
        hlogX
      _ ≤ ((m : ℝ) + 3) *
          (2 * Real.log ((K : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hlogY (by positivity)
      _ ≤ ((m : ℝ) + 3) *
          (2 * (δ * (2 * (K : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlogK'
            (by norm_num))
          (by positivity)
      _ = 4 * δ * ((m : ℝ) + 3) * (K : ℝ) := by
        ring
  let S := (Finset.Ioc X (2 * X)).filter
    (fun p => p.Prime ∧ p % 4 = 3)
  let B := S.filter
    (fun p => ∃ q e : ℕ, q.Prime ∧ 0 < e ∧
      Y < q ^ e * (q - 1) ∧
        q ^ e * (q - 1) ∣ m * (p - 1))
  have hB : ∀ p ∈ B,
      2 ≤ p ∧ p ≤ 2 * X ∧
        ∃ q e : ℕ,
          2 ≤ q ∧ 0 < e ∧
            Y < q ^ e * (q - 1) ∧
              q ^ e * (q - 1) ∣ m * (p - 1) := by
    intro p hp
    have hb :
        p ∈ S ∧
          ∃ q e : ℕ, q.Prime ∧ 0 < e ∧
            Y < q ^ e * (q - 1) ∧
              q ^ e * (q - 1) ∣ m * (p - 1) :=
      Finset.mem_filter.mp hp
    have hs :
        p ∈ Finset.Ioc X (2 * X) ∧
          (p.Prime ∧ p % 4 = 3) :=
      Finset.mem_filter.mp hb.1
    obtain ⟨hpX, hp₂X⟩ := Finset.mem_Ioc.mp hs.1
    obtain ⟨q, e, hq, he, hlarge, hdvd⟩ := hb.2
    exact ⟨by omega, hp₂X, q, e,
      hq.two_le, he, hlarge, hdvd⟩
  have hcount :
      (B.card : ℝ) ≤
        8 * (m : ℝ) * (X : ℝ) / (K : ℝ) := by
    calc
      (B.card : ℝ) ≤
          4 * ((2 * m * X : ℕ) : ℝ) / (K : ℝ) :=
        count_bad m X Y K hm hK hKY B hB
      _ = 8 * (m : ℝ) * (X : ℝ) / (K : ℝ) := by
        push_cast <;> ring
  change (B.card : ℝ) ≤
    ε * (X : ℝ) / Real.log (X : ℝ)
  apply (le_div_iff₀ hlogXpos).2
  calc
    (B.card : ℝ) * Real.log (X : ℝ) ≤
        (8 * (m : ℝ) * (X : ℝ) / (K : ℝ)) *
          Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right hcount hlogXpos.le
    _ ≤ (8 * (m : ℝ) * (X : ℝ) / (K : ℝ)) *
        (4 * δ * ((m : ℝ) + 3) * (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogBound (by positivity)
    _ = (δ * (32 * (m : ℝ) * ((m : ℝ) + 3))) *
          (X : ℝ) := by
      field_simp [hKR.ne'] <;> ring
    _ = ε * (X : ℝ) := by rw [hδeq]

end A301587LargeFactor

theorem OMA.solution : OMA.R_oeis_a301587_R1.H3 := by
  exact A301587LargeFactor.main_estimate
