import OMAReductions.R_mo_379086_R1

namespace OMA.P_mo_379086_R1_H2

open OMA.S_mo_379086
open DieStopped DieStream DieAnswer DieDriftLaw MeasureTheory Filter
open scoped ENNReal Topology

private noncomputable def stopped {n : ℕ} (w : Fin n → ℝ) (A C : ℝ) : (N : ℕ) → ℝ → Word n N → ℝ
  | 0, cur, _ => cur
  | N + 1, cur, u =>
      if A ≤ cur ∨ cur ≤ -C then cur else stopped w A C N (cur + w (u 0)) (Fin.tail u)

private def neverGe {n : ℕ} (w : Fin n → ℝ) (A : ℝ) : (N : ℕ) → ℝ → Word n N → Prop
  | 0, cur, _ => cur < A
  | N + 1, cur, u => cur < A ∧ neverGe w A N (cur + w (u 0)) (Fin.tail u)

private def alive {n : ℕ} (w : Fin n → ℝ) (A C : ℝ) : (N : ℕ) → ℝ → Word n N → Prop
  | 0, cur, _ => -C < cur ∧ cur < A
  | N + 1, cur, u => (-C < cur ∧ cur < A) ∧ alive w A C N (cur + w (u 0)) (Fin.tail u)

private lemma sum_stopped {n : ℕ} (w : Fin n → ℝ) (hzero : ∑ x : Fin n, w x = 0)
    (A C : ℝ) (N : ℕ) (cur : ℝ) :
    (∑ u : Word n N, stopped w A C N cur u) = (n : ℝ) ^ N * cur := by
  classical
  induction N generalizing cur with
  | zero =>
    simp [stopped]
  | succ N ih =>
    let e := Fin.consEquiv (fun _ : Fin (N + 1) => Fin n)
    have htail (x : Fin n) (u : Word n N) : Fin.tail (e (x, u)) = u := Fin.tail_cons _ _
    rw [← e.sum_comp, Fintype.sum_prod_type]
    by_cases hstop : A ≤ cur ∨ cur ≤ -C
    · simp only [e, Fin.consEquiv_apply, stopped, if_pos hstop, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, nsmul_eq_mul,
        Nat.cast_pow, pow_succ']
      ring
    · simp only [e, Fin.consEquiv_apply, stopped, if_neg hstop, Fin.cons_zero, htail, ih]
      calc ∑ x : Fin n, (n : ℝ) ^ N * (cur + w x)
          = (∑ _x : Fin n, (n : ℝ) ^ N * cur) + (n : ℝ) ^ N * (∑ x : Fin n, w x) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = (n : ℝ) ^ (N + 1) * cur := by
              rw [hzero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, pow_succ']
              ring

private lemma stopped_le_upper {n : ℕ} (w : Fin n → ℝ) {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ x : Fin n, w x ≤ B) (A C : ℝ) (N : ℕ) {cur : ℝ} (hcur : cur ≤ A + B)
    (u : Word n N) : stopped w A C N cur u ≤ A + B := by
  induction N generalizing cur with
  | zero => exact hcur
  | succ N ih =>
    dsimp only [stopped]
    split_ifs with hstop
    · exact hcur
    · push Not at hstop
      exact ih (by linarith [hB (u 0)]) (Fin.tail u)

private lemma stopped_le_neg_of_neverGe_not_alive {n : ℕ} (w : Fin n → ℝ) (A C : ℝ)
    (N : ℕ) (cur : ℝ) (u : Word n N)
    (hnev : neverGe w A N cur u) (hdead : ¬alive w A C N cur u) :
    stopped w A C N cur u ≤ -C := by
  induction N generalizing cur with
  | zero =>
    dsimp only [neverGe, alive, stopped] at hnev hdead ⊢
    by_contra hgt
    push Not at hgt
    exact hdead ⟨hgt, hnev⟩
  | succ N ih =>
    dsimp only [neverGe, alive, stopped] at hnev hdead ⊢
    by_cases hle : cur ≤ -C
    · rw [if_pos (Or.inr hle)]
      exact hle
    · push Not at hle
      have hnot_stop : ¬(A ≤ cur ∨ cur ≤ -C) := by
        rintro (h1 | h2) <;> linarith [hnev.1]
      rw [if_neg hnot_stop]
      have hdead' : ¬alive w A C N (cur + w (u 0)) (Fin.tail u) :=
        fun ha => hdead ⟨⟨hle, hnev.1⟩, ha⟩
      exact ih (cur + w (u 0)) (Fin.tail u) hnev.2 hdead'

private lemma partialSum_succ {n : ℕ} (w : Fin n → ℝ) (m : ℕ) (ω : ℕ → Fin n) :
    partialSum w (m + 1) ω = w (ω 0) + partialSum w m (fun j => ω (j + 1)) := by
  unfold partialSum
  rw [Fin.sum_univ_succ]
  rfl

private lemma neverGe_of_forall_partialSum {n : ℕ} (w : Fin n → ℝ) (A : ℝ) :
    ∀ (N : ℕ) (cur : ℝ) (ω : ℕ → Fin n),
      (∀ m : ℕ, cur + partialSum w m ω < A) →
      neverGe w A N cur (initialWord N ω)
  | 0, cur, ω, h => by
      have h0 := h 0
      unfold partialSum at h0
      simpa [neverGe] using h0
  | N + 1, cur, ω, h => by
      have h0 : cur < A := by
        have := h 0
        unfold partialSum at this
        simpa using this
      refine ⟨h0, ?_⟩
      have htail : Fin.tail (initialWord (N + 1) ω) = initialWord N (fun j => ω (j + 1)) := by
        funext i
        rfl
      rw [htail]
      refine neverGe_of_forall_partialSum w A N (cur + w (ω 0)) (fun j => ω (j + 1)) fun m => ?_
      have hm := h (m + 1)
      rw [partialSum_succ] at hm
      linarith

private noncomputable def cardAlive {n : ℕ} (w : Fin n → ℝ) (A C : ℝ) (N : ℕ) (cur : ℝ) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun u : Word n N => alive w A C N cur u)).card

private lemma cardAlive_zero {n : ℕ} (w : Fin n → ℝ) (A C : ℝ) (cur : ℝ) :
    cardAlive w A C 0 cur = if -C < cur ∧ cur < A then 1 else 0 := by
  classical
  dsimp only [cardAlive, alive]
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma cardAlive_eq_zero_of_outside {n : ℕ} (w : Fin n → ℝ) (A C : ℝ)
    (N : ℕ) {cur : ℝ} (hout : ¬(-C < cur ∧ cur < A)) :
    cardAlive w A C N cur = 0 := by
  classical
  cases N with
  | zero => simp [cardAlive_zero, hout]
  | succ N =>
    dsimp only [cardAlive]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hu
    exact hout hu.1

private lemma cardAlive_succ {n : ℕ} (w : Fin n → ℝ) (A C : ℝ) (N : ℕ) (cur : ℝ) :
    cardAlive w A C (N + 1) cur =
      if -C < cur ∧ cur < A then ∑ x : Fin n, cardAlive w A C N (cur + w x) else 0 := by
  classical
  split_ifs with h
  · dsimp only [cardAlive]
    rw [Finset.card_filter]
    conv_rhs => arg 2; ext x; rw [Finset.card_filter]
    let e := Fin.consEquiv (fun _ : Fin (N + 1) => Fin n)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
    have htail : Fin.tail (e (x, u)) = u := Fin.tail_cons _ _
    dsimp only [alive]
    simp [e, htail, h]
  · exact cardAlive_eq_zero_of_outside w A C (N + 1) h

private lemma cardAlive_add_le {n : ℕ} (w : Fin n → ℝ) (A C : ℝ) (M UB : ℕ)
    (hM : ∀ c : ℝ, cardAlive w A C M c ≤ UB) :
    ∀ (L : ℕ) (cur : ℝ), cardAlive w A C (L + M) cur ≤ cardAlive w A C L cur * UB
  | 0, cur => by
      rw [zero_add, cardAlive_zero]
      split_ifs with h
      · simpa using hM cur
      · rw [zero_mul, cardAlive_eq_zero_of_outside w A C M h]
  | L + 1, cur => by
      rw [Nat.succ_add, cardAlive_succ, cardAlive_succ]
      split_ifs with h
      · rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun x _ => cardAlive_add_le w A C M UB hM L (cur + w x)
      · simp

private lemma not_alive_run {n : ℕ} (w : Fin n → ℝ) (A C : ℝ) (x₀ : Fin n) :
    ∀ (L : ℕ) (cur : ℝ), A ≤ cur + (L : ℝ) * w x₀ →
      ¬alive w A C L cur (fun _ => x₀)
  | 0, cur, hle => by
      dsimp only [alive]
      intro ha
      have : A ≤ cur := by simpa using hle
      linarith [ha.2]
  | L + 1, cur, hle => by
      dsimp only [alive]
      rintro ⟨_, hnext⟩
      have htail : Fin.tail (fun _ : Fin (L + 1) => x₀) = (fun _ : Fin L => x₀) := by
        funext i; rfl
      rw [htail] at hnext
      have hle' : A ≤ (cur + w x₀) + (L : ℝ) * w x₀ := by
        push_cast at hle
        linarith
      exact not_alive_run w A C x₀ L (cur + w x₀) hle' hnext

private lemma cardAlive_block_le {n : ℕ} (w : Fin n → ℝ) (A C : ℝ)
    (x₀ : Fin n) (hx₀ : 1 ≤ w x₀) {L : ℕ} (hL : A + C ≤ (L : ℝ)) (cur : ℝ) :
    cardAlive w A C L cur ≤ n ^ L - 1 := by
  classical
  have hn_pos : 0 < n := Fin.pos x₀
  have hpow_pos : 1 ≤ n ^ L := Nat.one_le_pow L n hn_pos
  by_cases hout : -C < cur ∧ cur < A
  · have hnot : ¬alive w A C L cur (fun _ => x₀) := by
      apply not_alive_run w A C x₀ L cur
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have hm : (L : ℝ) * 1 ≤ (L : ℝ) * w x₀ := mul_le_mul_of_nonneg_left hx₀ hL_nn
      linarith [hout.1]
    have hlt : cardAlive w A C L cur < (Finset.univ : Finset (Word n L)).card := by
      dsimp only [cardAlive]
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩
      intro hsub
      have hmem := hsub (Finset.mem_univ (fun _ : Fin L => x₀))
      exact hnot (Finset.mem_filter.mp hmem).2
    have hcard : (Finset.univ : Finset (Word n L)).card = n ^ L := by
      simp [Fintype.card_pi]
    rw [hcard] at hlt
    omega
  · rw [cardAlive_eq_zero_of_outside w A C L hout]
    exact Nat.zero_le _

private lemma cardAlive_mul_le {n : ℕ} (w : Fin n → ℝ) (A C : ℝ)
    (x₀ : Fin n) (hx₀ : 1 ≤ w x₀) {L : ℕ} (hL : A + C ≤ (L : ℝ)) :
    ∀ (K : ℕ) (cur : ℝ), cardAlive w A C (K * L) cur ≤ (n ^ L - 1) ^ K
  | 0, cur => by
      rw [zero_mul, pow_zero, cardAlive_zero]
      split_ifs <;> omega
  | K + 1, cur => by
      have hmul : (K + 1) * L = L + K * L := by rw [Nat.succ_mul, add_comm]
      rw [hmul, pow_succ']
      exact le_trans
        (cardAlive_add_le w A C (K * L) ((n ^ L - 1) ^ K)
          (cardAlive_mul_le w A C x₀ hx₀ hL K) L cur)
        (Nat.mul_le_mul_right _ (cardAlive_block_le w A C x₀ hx₀ hL cur))

private lemma word_prob {n : ℕ} (hn : 0 < n) (N : ℕ) (P : Word n N → Prop) [DecidablePred P] :
    (law n).real {ω | P (initialWord N ω)} =
      ((n : ℝ)⁻¹) ^ N * ((Finset.univ.filter P).card : ℝ) := by
  have hm : Measurable (@initialWord n N) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let indNat : Word n N → ℕ := fun u => if P u then 1 else 0
  have hs : MeasurableSet {ω | P (initialWord N ω)} := by
    have heq : {ω | P (initialWord N ω)} = (indNat ∘ initialWord N) ⁻¹' ({1} : Set ℕ) := by
      ext ω
      by_cases h : P (initialWord N ω) <;> simp [indNat, h]
    rw [heq]
    exact ((measurable_of_finite indNat).comp hm) (measurableSet_singleton 1)
  rw [← integral_indicator_one hs]
  have hcongr : ∀ ω, ({ω' | P (initialWord N ω')} : Set (ℕ → Fin n)).indicator 1 ω =
      (fun u : Word n N => if P u then (1 : ℝ) else 0) (initialWord N ω) := by
    intro ω
    by_cases h : P (initialWord N ω) <;> simp [Set.indicator, h]
  rw [integral_congr_ae (ae_of_all _ hcongr),
    OMA.R_mo_379086_R1.wordIntegral n N hn (fun u => if P u then (1 : ℝ) else 0)]
  congr 1
  simp only [Finset.sum_boole]

private lemma finite_horizon_neverGe_bound {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℝ) (hzero : ∑ x : Fin n, w x = 0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x : Fin n, w x ≤ B)
    {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (N : ℕ) :
    (law n).real {ω | neverGe w A N 0 (initialWord N ω)} ≤
      (A + B) / C + ((n : ℝ)⁻¹) ^ N * (cardAlive w A C N 0 : ℝ) := by
  classical
  let F : Finset (Word n N) := Finset.univ.filter (fun u => neverGe w A N 0 u)
  let G : Finset (Word n N) := Finset.univ.filter (fun u => alive w A C N 0 u)
  let D : Finset (Word n N) := F \ G
  let R : Finset (Word n N) := Finset.univ \ D
  have hD_sub : D ⊆ Finset.univ := Finset.subset_univ D
  have hsum0 : (∑ u : Word n N, stopped w A C N 0 u) = 0 := by
    rw [sum_stopped w hzero A C N 0, mul_zero]
  have hsplit : (∑ u ∈ R, stopped w A C N 0 u) + (∑ u ∈ D, stopped w A C N 0 u) = 0 := by
    rw [Finset.sum_sdiff hD_sub, hsum0]
  have hD_bd : (∑ u ∈ D, stopped w A C N 0 u) ≤ (D.card : ℝ) * (-C) := by
    calc (∑ u ∈ D, stopped w A C N 0 u)
        ≤ ∑ _u ∈ D, (-C) := by
            refine Finset.sum_le_sum fun u hu => ?_
            obtain ⟨huF, huG⟩ := Finset.mem_sdiff.mp hu
            exact stopped_le_neg_of_neverGe_not_alive w A C N 0 u
              (Finset.mem_filter.mp huF).2 fun ha => huG (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ha⟩)
      _ = (D.card : ℝ) * (-C) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hR_bd : (∑ u ∈ R, stopped w A C N 0 u) ≤ ((n : ℝ) ^ N) * (A + B) := by
    have hcur0 : (0 : ℝ) ≤ A + B := by linarith
    have hR_card : (R.card : ℝ) ≤ (n : ℝ) ^ N := by
      have hc : R.card ≤ (Finset.univ : Finset (Word n N)).card := Finset.card_le_card (Finset.subset_univ R)
      have huniv : (Finset.univ : Finset (Word n N)).card = n ^ N := by simp [Fintype.card_pi]
      rw [huniv] at hc
      exact_mod_cast hc
    calc (∑ u ∈ R, stopped w A C N 0 u)
        ≤ ∑ _u ∈ R, (A + B) :=
            Finset.sum_le_sum fun u _ => stopped_le_upper w hB0 hB A C N hcur0 u
      _ = (R.card : ℝ) * (A + B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ N) * (A + B) := mul_le_mul_of_nonneg_right hR_card hcur0
  have hCD : C * (D.card : ℝ) ≤ ((n : ℝ) ^ N) * (A + B) := by
    linarith
  have hF_sub : F ⊆ D ∪ G := by
    intro u hu
    by_cases huG : u ∈ G
    · exact Finset.mem_union_right _ huG
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, huG⟩)
  have hF_card_nat : F.card ≤ D.card + G.card :=
    le_trans (Finset.card_le_card hF_sub) (Finset.card_union_le D G)
  have hF_card : (F.card : ℝ) ≤ (D.card : ℝ) + (G.card : ℝ) := by exact_mod_cast hF_card_nat
  have hCF : C * (F.card : ℝ) ≤ ((n : ℝ) ^ N) * (A + B) + C * (G.card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hF_card hC.le
    linarith
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_pos : (0 : ℝ) < ((n : ℝ)⁻¹) ^ N := pow_pos (inv_pos.mpr hn_real_pos) N
  have hinv_cancel : ((n : ℝ)⁻¹) ^ N * ((n : ℝ) ^ N) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hn_real_pos.ne', one_pow]
  have hwprob := word_prob hn N (fun u => neverGe w A N 0 u)
  rw [hwprob]
  change ((n : ℝ)⁻¹) ^ N * (F.card : ℝ) ≤
    (A + B) / C + ((n : ℝ)⁻¹) ^ N * (G.card : ℝ)
  rw [← sub_le_iff_le_add, le_div_iff₀ hC]
  have hm := mul_le_mul_of_nonneg_left hCF hinv_pos.le
  calc (((n : ℝ)⁻¹) ^ N * (F.card : ℝ) - ((n : ℝ)⁻¹) ^ N * (G.card : ℝ)) * C
      = ((n : ℝ)⁻¹) ^ N * (C * (F.card : ℝ)) -
        ((n : ℝ)⁻¹) ^ N * (C * (G.card : ℝ)) := by ring
    _ ≤ ((n : ℝ)⁻¹) ^ N * (((n : ℝ) ^ N) * (A + B) + C * (G.card : ℝ)) -
        ((n : ℝ)⁻¹) ^ N * (C * (G.card : ℝ)) := by linarith
    _ = (((n : ℝ)⁻¹) ^ N * ((n : ℝ) ^ N)) * (A + B) := by ring
    _ = A + B := by rw [hinv_cancel, one_mul]

private lemma unbounded_above_ae {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℝ) (hzero : ∑ x : Fin n, w x = 0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x : Fin n, w x ≤ B)
    (x₀ : Fin n) (hx₀ : 1 ≤ w x₀) :
    ∀ᵐ ω ∂law n, ∀ M : ℕ, ∃ m : ℕ, (M : ℝ) ≤ partialSum w m ω := by
  let _ := OMA.R_mo_379086_R1.atomProb n hn
  have _ : IsProbabilityMeasure (law n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  rw [ae_all_iff]
  intro M
  let A : ℝ := (M : ℝ) + 1
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  suffices hnull : (law n) {ω | ∀ m : ℕ, partialSum w m ω < A} = 0 by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro ω hnot m
    change ¬∃ m', (M : ℝ) ≤ partialSum w m' ω at hnot
    push Not at hnot
    exact lt_of_lt_of_le (hnot m) (by dsimp only [A]; linarith)
  by_contra hne
  have hpos_enn : 0 < (law n) {ω | ∀ m : ℕ, partialSum w m ω < A} :=
    pos_iff_ne_zero.mpr hne
  have hfin : (law n) {ω | ∀ m : ℕ, partialSum w m ω < A} ≠ ⊤ :=
    measure_ne_top (law n) _
  let ε : ℝ := ((law n) {ω | ∀ m : ℕ, partialSum w m ω < A}).toReal
  have hε_pos : 0 < ε := ENNReal.toReal_pos hne hfin
  let C : ℝ := 2 * (A + B) / ε + 1
  have hAB_pos : 0 < A + B := by linarith
  have hC_gt : 2 * (A + B) / ε < C := by dsimp only [C]; linarith
  have hC_pos : 0 < C := lt_trans (div_pos (by positivity) hε_pos) hC_gt
  have hterm1 : (A + B) / C < ε / 2 := by
    rw [div_lt_iff₀ hC_pos]
    have h1 : (2 * (A + B) / ε) * (ε / 2) = A + B := by
      field_simp [hε_pos.ne']
    have h2 : (2 * (A + B) / ε) * (ε / 2) < C * (ε / 2) :=
      mul_lt_mul_of_pos_right hC_gt (by positivity)
    linarith
  let L : ℕ := Nat.ceil (A + C) + 1
  have hL_ge : A + C ≤ (L : ℝ) := by
    dsimp only [L]
    push_cast
    linarith [Nat.le_ceil (A + C)]
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnL_pos_nat : 1 ≤ n ^ L := Nat.one_le_pow L n hn
  let r : ℝ := ((n ^ L - 1 : ℕ) : ℝ) / ((n : ℝ) ^ L)
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (pow_pos hn_real_pos L), Nat.cast_sub hnL_pos_nat, Nat.cast_pow, Nat.cast_one]
    linarith
  have htend : Tendsto (fun K : ℕ => r ^ K) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1
  have hev := htend.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))
  obtain ⟨K, hK⟩ := hev.exists
  let E : Set (ℕ → Fin n) := {ω | ∀ m : ℕ, partialSum w m ω < A}
  let E_KL : Set (ℕ → Fin n) := {ω | neverGe w A (K * L) 0 (initialWord (K * L) ω)}
  have hsub : E ⊆ E_KL := by
    intro ω hω
    refine neverGe_of_forall_partialSum w A (K * L) 0 ω fun m => ?_
    simpa using hω m
  have hmeas_le : (law n) E ≤ (law n) E_KL := measure_mono hsub
  have hreal_le : ε ≤ (law n).real E_KL :=
    ENNReal.toReal_mono (measure_ne_top (law n) E_KL) hmeas_le
  have hfin_bd := finite_horizon_neverGe_bound hn w hzero hB0 hB hA_pos hC_pos (K * L)
  have halive_nat := cardAlive_mul_le w A C x₀ hx₀ hL_ge K 0
  have halive_real : (cardAlive w A C (K * L) 0 : ℝ) ≤ (((n ^ L - 1 : ℕ) : ℝ)) ^ K := by
    exact_mod_cast halive_nat
  have hterm2 : ((n : ℝ)⁻¹) ^ (K * L) * (cardAlive w A C (K * L) 0 : ℝ) ≤ r ^ K := by
    have hpow_eq : ((n : ℝ)⁻¹) ^ (K * L) * (((n ^ L - 1 : ℕ) : ℝ)) ^ K = r ^ K := by
      dsimp only [r]
      rw [div_pow, mul_comm K L, pow_mul, inv_pow]
      ring
    calc ((n : ℝ)⁻¹) ^ (K * L) * (cardAlive w A C (K * L) 0 : ℝ)
        ≤ ((n : ℝ)⁻¹) ^ (K * L) * (((n ^ L - 1 : ℕ) : ℝ)) ^ K :=
            mul_le_mul_of_nonneg_left halive_real (by positivity)
      _ = r ^ K := hpow_eq
  linarith

private lemma limsup_eq_top_of_unbounded (f : ℕ → ℝ)
    (hunb : ∀ M : ℕ, ∃ m : ℕ, (M : ℝ) ≤ f m) :
    limsup (fun N => (f N : EReal)) atTop = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have hfreq : ∃ᶠ N in atTop, ((y + 1 : ℝ) : EReal) ≤ (f N : EReal) := by
    rw [frequently_atTop]
    intro N₀
    let S₀ : Finset ℝ := (Finset.range (N₀ + 1)).image f
    have hS₀_ne : S₀.Nonempty :=
      ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.zero_lt_succ N₀))⟩
    let B₀ : ℝ := S₀.sup' hS₀_ne id
    let M : ℕ := Nat.ceil (max (y + 1) B₀) + 1
    obtain ⟨m, hm⟩ := hunb M
    have hM_gt_B : B₀ < (M : ℝ) := by
      dsimp only [M]
      push_cast
      linarith [le_max_right (y + 1) B₀, Nat.le_ceil (max (y + 1) B₀)]
    have hM_ge_y1 : y + 1 ≤ (M : ℝ) := by
      dsimp only [M]
      push_cast
      linarith [le_max_left (y + 1) B₀, Nat.le_ceil (max (y + 1) B₀)]
    have hm_ge : N₀ ≤ m := by
      by_contra hlt
      push Not at hlt
      have hmem : f m ∈ S₀ :=
        Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))
      have hle : f m ≤ B₀ := Finset.le_sup' id hmem
      linarith
    exact ⟨m, hm_ge, EReal.coe_le_coe_iff.mpr (le_trans hM_ge_y1 hm)⟩
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith))
    (le_limsup_of_frequently_le' hfreq)

private lemma liminf_eq_bot_of_unbounded_below (f : ℕ → ℝ)
    (hunb : ∀ M : ℕ, ∃ m : ℕ, (M : ℝ) ≤ -f m) :
    liminf (fun N => (f N : EReal)) atTop = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  have hfreq : ∃ᶠ N in atTop, (f N : EReal) ≤ ((y - 1 : ℝ) : EReal) := by
    rw [frequently_atTop]
    intro N₀
    let S₀ : Finset ℝ := (Finset.range (N₀ + 1)).image (fun j => -f j)
    have hS₀_ne : S₀.Nonempty :=
      ⟨-f 0, Finset.mem_image_of_mem (fun j => -f j) (Finset.mem_range.mpr (Nat.zero_lt_succ N₀))⟩
    let B₀ : ℝ := S₀.sup' hS₀_ne id
    let M : ℕ := Nat.ceil (max (-(y - 1)) B₀) + 1
    obtain ⟨m, hm⟩ := hunb M
    have hM_gt_B : B₀ < (M : ℝ) := by
      dsimp only [M]
      push_cast
      linarith [le_max_right (-(y - 1)) B₀, Nat.le_ceil (max (-(y - 1)) B₀)]
    have hM_ge_ym1 : -(y - 1) ≤ (M : ℝ) := by
      dsimp only [M]
      push_cast
      linarith [le_max_left (-(y - 1)) B₀, Nat.le_ceil (max (-(y - 1)) B₀)]
    have hm_ge : N₀ ≤ m := by
      by_contra hlt
      push Not at hlt
      have hmem : -f m ∈ S₀ :=
        Finset.mem_image_of_mem (fun j => -f j) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))
      have hle : -f m ≤ B₀ := Finset.le_sup' id hmem
      linarith
    exact ⟨m, hm_ge, EReal.coe_le_coe_iff.mpr (by linarith)⟩
  exact lt_of_le_of_lt (liminf_le_of_frequently_le' hfreq)
    (EReal.coe_lt_coe_iff.mpr (by linarith))

theorem h2_proof :
    ∀ n k : ℕ, 1 ≤ k → k < n → drift n k = 0 → ∀ᵐ ω ∂law n,
      let S := fun N => (DieDriftLaw.partialSum (score k) N ω : EReal)
      limsup S atTop = ⊤ ∧ liminf S atTop = ⊥ := by
  intro n k h1 hkn hdrift
  have hn : 0 < n := by omega
  have h2n_ne : (2 : ℝ) * (n : ℝ) ≠ 0 := by positivity
  have hsum_pos : ∑ x : Fin n, score k x = 0 := by
    have hfg := OMA.R_mo_379086_R1.face_gain n k hkn.le
    unfold drift at hdrift
    have hnum : 2 * (k : ℝ) * ((k : ℝ) + 1) - (n : ℝ) * ((n : ℝ) + 1) = 0 :=
      (div_eq_zero_iff.mp hdrift).resolve_right h2n_ne
    unfold score
    linarith
  have hsum_neg : ∑ x : Fin n, (-score k x) = 0 := by
    rw [Finset.sum_neg_distrib, hsum_pos, neg_zero]
  have hbd_pos : ∀ x : Fin n, score k x ≤ (n : ℝ) := by
    intro x
    have hx_le : x.val + 1 ≤ n := Nat.succ_le_of_lt x.isLt
    have hx_real : ((x.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hx_le
    unfold score gain
    split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) (x.val + 1)]
  have hbd_neg : ∀ x : Fin n, -score k x ≤ (n : ℝ) := by
    intro x
    have hx_le : x.val + 1 ≤ n := Nat.succ_le_of_lt x.isLt
    have hx_real : ((x.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hx_le
    unfold score gain
    split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) (x.val + 1)]
  let x₀ : Fin n := ⟨0, hn⟩
  have hx₀ : 1 ≤ score k x₀ := by
    change 1 ≤ gain k (0 + 1)
    unfold gain
    rw [if_pos h1]
    norm_num
  let x₁ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hx₁ : 1 ≤ -score k x₁ := by
    have hval : x₁.val + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
    change 1 ≤ -gain k (x₁.val + 1)
    rw [hval]
    unfold gain
    rw [if_neg (by omega : ¬n ≤ k), neg_neg]
    have hn1 : 1 ≤ n := by omega
    exact_mod_cast hn1
  have hae_pos := unbounded_above_ae hn (score k) hsum_pos (Nat.cast_nonneg n) hbd_pos x₀ hx₀
  have hae_neg := unbounded_above_ae hn (fun x => -score k x) hsum_neg
    (Nat.cast_nonneg n) hbd_neg x₁ hx₁
  filter_upwards [hae_pos, hae_neg] with ω hpos hneg
  refine ⟨limsup_eq_top_of_unbounded _ hpos, liminf_eq_bot_of_unbounded_below _ fun M => ?_⟩
  obtain ⟨m, hm⟩ := hneg M
  refine ⟨m, ?_⟩
  have heq : partialSum (fun x => -score k x) m ω = -partialSum (score k) m ω := by
    unfold partialSum
    simp [Finset.sum_neg_distrib]
  linarith

end OMA.P_mo_379086_R1_H2

theorem OMA.solution : OMA.R_mo_379086_R1.H2 :=
  OMA.P_mo_379086_R1_H2.h2_proof
