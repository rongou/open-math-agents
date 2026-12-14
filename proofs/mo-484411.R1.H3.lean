import OMAReductions.R_mo_484411_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-484411.lean (author @AndrewG179)
-- The declarations below are copied verbatim from that merged proof, trimmed to the dependency closure of
-- OMA.S_mo_484411.bridge_upper (declarations nothing here uses are dropped), followed by this step's proof.


namespace OMA.S_mo_484411

open MeasureTheory

lemma emb_nonempty {m n : ℕ} (h : m ≤ n) : (Finset.univ : Finset (Fin m ↪ Fin n)).Nonempty :=
  ⟨Fin.castLEEmb h, Finset.mem_univ _⟩

lemma matchingCost_eq {m n : ℕ} (h : m ≤ n) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    matchingCost x y = Finset.univ.inf' (emb_nonempty h) (fun e : Fin m ↪ Fin n => ∑ i, |x i - y (e i)|) := by
  rw [Finset.inf'_eq_csInf_image, matchingCost, Finset.coe_univ, Set.image_univ]

lemma matchingCost_le {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) (e : Fin m ↪ Fin n) :
    matchingCost x y ≤ ∑ i, |x i - y (e i)| := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨f, rfl⟩; positivity⟩
  · exact ⟨e, rfl⟩

lemma cost_continuous {m n : ℕ} (h : m ≤ n) :
    Continuous (fun u : Fin (m + n) → ℝ =>
      matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))) := by
  simp_rw [matchingCost_eq h]
  apply Continuous.finset_inf'_apply
  intro e _
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply (Fin.castAdd n i)).sub (continuous_apply (Fin.natAdd m (e i)))).abs

def cube (N : ℕ) : Set (Fin N → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)

lemma cost_integrableOn {m n : ℕ} (h : m ≤ n) :
    IntegrableOn (fun u : Fin (m + n) → ℝ =>
      matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))) (cube (m+n)) := by
  apply (cost_continuous h).continuousOn.integrableOn_compact
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

lemma cube_measure (N : ℕ) :
    (volume : Measure (Fin N → ℝ)).restrict (cube N) =
      Measure.pi (fun _ => (volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  rw [volume_pi, cube, Measure.restrict_pi_pi]

instance : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  constructor; simp

noncomputable abbrev unif : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 1)

lemma expectedCost_eq (m n : ℕ) : expectedCost m n =
    ∫ u, matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))
      ∂(Measure.pi fun _ => unif) := by
  unfold expectedCost
  rw [show Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) = cube (m + n) from rfl, cube_measure]

lemma cost_integrable {m n : ℕ} (h : m ≤ n) :
    Integrable (fun u : Fin (m + n) → ℝ =>
      matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j)))
      (Measure.pi fun _ => unif) := by
  have := cost_integrableOn h
  rw [IntegrableOn, cube_measure] at this
  exact this

noncomputable def ind (a t : ℝ) : ℝ := if a ≤ t then 1 else 0

lemma ind_meas2 : Measurable (fun p : ℝ × ℝ => ind p.1 p.2) := by
  unfold ind
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const measurable_const

lemma abs_ind_sub (a b t : ℝ) :
    |ind a t - ind b t| = (Set.Ico (min a b) (max a b)).indicator 1 t := by
  unfold ind
  simp only [Set.indicator, Set.mem_Ico, Pi.one_apply]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    by_cases h1 : a ≤ t
    · by_cases h2 : b ≤ t
      · rw [if_pos h1, if_pos h2, if_neg (by intro h; linarith [h.2])]; simp
      · rw [if_pos h1, if_neg h2, if_pos ⟨h1, by linarith⟩]; simp
    · rw [if_neg h1, if_neg (by intro h; linarith), if_neg (by intro h; exact h1 h.1)]; simp
  · rw [min_eq_right hab, max_eq_left hab]
    by_cases h1 : b ≤ t
    · by_cases h2 : a ≤ t
      · rw [if_pos h1, if_pos h2, if_neg (by intro h; linarith [h.2])]; simp
      · rw [if_pos h1, if_neg h2, if_pos ⟨h1, by linarith⟩]; simp
    · rw [if_neg h1, if_neg (by intro h; linarith), if_neg (by intro h; exact h1 h.1)]; simp

lemma abs_eq_int (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |a - b| = ∫ t, |ind a t - ind b t| ∂unif := by
  simp_rw [abs_ind_sub]
  rw [integral_indicator_one measurableSet_Ico, measureReal_restrict_apply measurableSet_Ico]
  have hsub : Set.Ico (min a b) (max a b) ⊆ Set.Icc 0 1 := by
    intro t ht
    rw [Set.mem_Ico] at ht
    constructor
    · exact le_trans (le_min ha.1 hb.1) ht.1
    · exact le_trans ht.2.le (max_le ha.2 hb.2)
  rw [Set.inter_eq_left.mpr hsub, Real.volume_real_Ico_of_le (min_le_max)]
  rw [max_sub_min_eq_abs, abs_sub_comm]

lemma ind_nonneg (a t : ℝ) : 0 ≤ ind a t := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (a t : ℝ) : ind a t ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_meas_t (a : ℝ) : Measurable (fun t => ind a t) :=
  ind_meas2.comp (measurable_const.prodMk measurable_id)
lemma abs_ind_sub_integrable (a b : ℝ) : Integrable (fun t => |ind a t - ind b t|) unif := by
  apply Integrable.of_bound (C := 1)
  · exact ((ind_meas_t a).sub (ind_meas_t b)).abs.aestronglyMeasurable
  · apply Filter.Eventually.of_forall; intro t
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [ind_nonneg a t, ind_le_one a t, ind_nonneg b t, ind_le_one b t]

lemma ae_cube {N : ℕ} : ∀ᵐ u ∂(Measure.pi fun _ : Fin N => unif), ∀ k, u k ∈ Set.Icc (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro k
  exact (Measure.tendsto_eval_ae_ae (i := k)).eventually (ae_restrict_mem measurableSet_Icc)

section Walk
open Classical

variable {N : ℕ}

noncomputable def sg (B : Finset (Fin N)) (q : Fin N) : ℤ := if q ∈ B then 1 else -1

noncomputable def Wk (B : Finset (Fin N)) (i : ℕ) : ℤ := ∑ q : Fin N, if q.val < i then sg B q else 0

lemma Wk_zero (B : Finset (Fin N)) : Wk B 0 = 0 := by simp [Wk]

lemma Wk_succ (B : Finset (Fin N)) (i : ℕ) (h : i < N) : Wk B (i + 1) = Wk B i + sg B ⟨i, h⟩ := by
  unfold Wk
  have : ∀ q : Fin N, (if q.val < i + 1 then sg B q else 0) =
      (if q.val < i then sg B q else 0) + (if q = ⟨i, h⟩ then sg B q else 0) := by
    intro q
    by_cases h1 : q.val < i
    · have : q ≠ ⟨i, h⟩ := fun e => by rw [e] at h1; simp at h1
      rw [if_pos (by omega), if_pos h1, if_neg this]; ring
    · by_cases h2 : q = ⟨i, h⟩
      · subst h2; simp
      · have : q.val ≠ i := fun e => h2 (Fin.ext e)
        rw [if_neg (by omega), if_neg h1, if_neg h2]; ring
  simp_rw [this, Finset.sum_add_distrib]
  simp

lemma Wk_diff (B : Finset (Fin N)) (a b : ℕ) (hab : a ≤ b) :
    Wk B b - Wk B a = ∑ q : Fin N, if a ≤ q.val ∧ q.val < b then sg B q else 0 := by
  unfold Wk
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro q _
  by_cases h1 : q.val < a
  · rw [if_pos (by omega), if_pos h1, if_neg (by omega)]; ring
  · by_cases h2 : q.val < b
    · rw [if_pos h2, if_neg h1, if_pos ⟨by omega, h2⟩]; ring
    · rw [if_neg h2, if_neg h1, if_neg (by omega)]; ring

lemma sum_sg (B : Finset (Fin N)) : ∑ q : Fin N, sg B q = 2 * (B.card : ℤ) - N := by
  have : ∀ q : Fin N, sg B q = 2 * (if q ∈ B then (1:ℤ) else 0) - 1 := by
    intro q; unfold sg; split_ifs <;> norm_num
  simp_rw [this]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

lemma Wk_top (B : Finset (Fin N)) (i : ℕ) (h : N ≤ i) : Wk B i = 2 * (B.card : ℤ) - N := by
  rw [← sum_sg]; unfold Wk
  apply Finset.sum_congr rfl; intro q _; rw [if_pos (by omega)]

lemma Wk_diff_le (B : Finset (Fin N)) (a b : ℕ) (hab : a ≤ b) : Wk B b - Wk B a ≤ B.card := by
  rw [Wk_diff B a b hab]
  calc (∑ q : Fin N, if a ≤ q.val ∧ q.val < b then sg B q else 0)
      ≤ ∑ q : Fin N, (if q ∈ B then (1:ℤ) else 0) := by
        apply Finset.sum_le_sum; intro q _
        unfold sg; split_ifs <;> norm_num
    _ = B.card := by rw [Finset.sum_boole]; simp

lemma Wk_step (B : Finset (Fin N)) (i : ℕ) (h : i < N) :
    Wk B (i + 1) = Wk B i + 1 ∨ Wk B (i + 1) = Wk B i - 1 := by
  rw [Wk_succ B i h]; unfold sg; split_ifs
  · left; rfl
  · right; ring

lemma Wk_up (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) : Wk B (p.val + 1) = Wk B p.val + 1 := by
  rw [Wk_succ B p.val p.2]; unfold sg; rw [if_pos hp]

lemma ivt_down (B : Finset (Fin N)) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (c : ℤ)
    (h1 : Wk B b ≤ c) (h2 : c ≤ Wk B a) : ∃ i, a ≤ i ∧ i ≤ b ∧ Wk B i = c := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_refl _, le_refl _, le_antisymm h1 h2⟩
  | succ b hab ih =>
    by_cases hc : Wk B b ≤ c
    · obtain ⟨i, h3, h4, h5⟩ := ih (by omega) hc
      exact ⟨i, h3, by omega, h5⟩
    · refine ⟨b + 1, by omega, le_refl _, ?_⟩
      rcases Wk_step B b (by omega) with h | h <;> omega

lemma no_return_above (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (K : ℕ) (hK : K ≤ N)
    (h : ∀ r, p.val < r → r ≤ K → Wk B r ≠ Wk B p.val) :
    ∀ r, p.val < r → r ≤ K → Wk B p.val < Wk B r := by
  intro r hr1 hr2
  by_contra hc
  push Not at hc
  have hu := Wk_up B p hp
  obtain ⟨i, h1, h2, h3⟩ := ivt_down B (p.val + 1) r (by omega) (by omega) (Wk B p.val) hc (by omega)
  exact h i (by omega) (by omega) h3

end Walk

section Match
open Classical

variable {N : ℕ}

def ret (B : Finset (Fin N)) (p : Fin N) : Prop := ∃ r, p.val < r ∧ r ≤ N ∧ Wk B r = Wk B p.val

lemma hit_ex (B : Finset (Fin N)) (p : Fin N) : ∃ h, h ≤ N ∧ Wk B h = Wk B p.val := ⟨p.val, p.2.le, rfl⟩

noncomputable def fm (B : Finset (Fin N)) (p : Fin N) : ℕ :=
  if h : ret B p then Nat.find h - 1 else Nat.find (hit_ex B p) - 1

lemma fm_ret_facts (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (h : ret B p) :
    p.val + 1 ≤ fm B p ∧ fm B p < N ∧ Wk B (fm B p + 1) = Wk B p.val ∧
      ∀ r, p.val < r → r ≤ fm B p → Wk B r ≠ Wk B p.val := by
  have spec := Nat.find_spec h
  have hu := Wk_up B p hp
  have hne : Nat.find h ≠ p.val + 1 := by
    intro e; have := spec.2.2; rw [e, hu] at this; omega
  have hf : fm B p = Nat.find h - 1 := by unfold fm; rw [dif_pos h]
  rw [hf]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [show Nat.find h - 1 + 1 = Nat.find h by omega]; exact spec.2.2
  · intro r h1 h2 h3
    exact Nat.find_min h (show r < Nat.find h by omega) ⟨h1, by omega, h3⟩

lemma fm_left_facts (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (hm : 2 * B.card ≤ N)
    (h : ¬ ret B p) :
    fm B p < p.val ∧ Wk B (fm B p + 1) = Wk B p.val ∧ (∀ r, r ≤ fm B p → Wk B r ≠ Wk B p.val) ∧
      Wk B p.val < 0 := by
  have hnr : ∀ r, p.val < r → r ≤ N → Wk B r ≠ Wk B p.val := by
    intro r h1 h2 h3; exact h ⟨r, h1, h2, h3⟩
  have habove := no_return_above B p hp N le_rfl hnr
  have hWN := Wk_top B N le_rfl
  have hneg : Wk B p.val < 0 := by
    have := habove N p.2 le_rfl
    have : (2 * B.card : ℤ) ≤ N := by exact_mod_cast hm
    omega
  have spec := Nat.find_spec (hit_ex B p)
  have hle : Nat.find (hit_ex B p) ≤ p.val := Nat.find_min' _ ⟨p.2.le, rfl⟩
  have hne0 : Nat.find (hit_ex B p) ≠ 0 := by
    intro e; have := spec.2; rw [e, Wk_zero] at this; omega
  have hf : fm B p = Nat.find (hit_ex B p) - 1 := by unfold fm; rw [dif_neg h]
  rw [hf]
  refine ⟨by omega, ?_, ?_, hneg⟩
  · rw [show Nat.find (hit_ex B p) - 1 + 1 = Nat.find (hit_ex B p) by omega]; exact spec.2
  · intro r h1 h3
    exact Nat.find_min (hit_ex B p) (show r < Nat.find (hit_ex B p) by omega) ⟨by omega, h3⟩

lemma fm_lt (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (hm : 2 * B.card ≤ N) : fm B p < N := by
  by_cases h : ret B p
  · exact (fm_ret_facts B p hp h).2.1
  · have := (fm_left_facts B p hp hm h).1; omega

lemma fm_notin (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (hm : 2 * B.card ≤ N) :
    (⟨fm B p, fm_lt B p hp hm⟩ : Fin N) ∉ B := by
  intro hq
  have hu := Wk_up B ⟨fm B p, fm_lt B p hp hm⟩ hq
  simp only at hu
  by_cases h : ret B p
  · obtain ⟨h1, h2, h3, h4⟩ := fm_ret_facts B p hp h
    have hnr : ∀ r, p.val < r → r ≤ fm B p → Wk B r ≠ Wk B p.val := h4
    have := no_return_above B p hp (fm B p) h2.le hnr (fm B p) (by omega) le_rfl
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := fm_left_facts B p hp hm h
    -- Wk (fm) = Wk p - 1 < Wk p < 0 = Wk 0
    have hlow : Wk B (fm B p) ≤ Wk B p.val := by omega
    obtain ⟨i, hi1, hi2, hi3⟩ := ivt_down B 0 (fm B p) (Nat.zero_le _) (by omega) (Wk B p.val) hlow
      (by rw [Wk_zero]; omega)
    exact h3 i hi2 hi3

lemma fm_inj (B : Finset (Fin N)) (hm : 2 * B.card ≤ N) (p p' : Fin N) (hp : p ∈ B) (hp' : p' ∈ B)
    (e : fm B p = fm B p') : p = p' := by
  by_contra hne
  have hne' : p.val ≠ p'.val := fun h => hne (Fin.ext h)
  have lev : Wk B p.val = Wk B p'.val := by
    have a : Wk B (fm B p + 1) = Wk B p.val := by
      by_cases h : ret B p
      · exact (fm_ret_facts B p hp h).2.2.1
      · exact (fm_left_facts B p hp hm h).2.1
    have b : Wk B (fm B p' + 1) = Wk B p'.val := by
      by_cases h : ret B p'
      · exact (fm_ret_facts B p' hp' h).2.2.1
      · exact (fm_left_facts B p' hp' hm h).2.1
    rw [← a, ← b, e]
  -- generic: if q has ret and other has same level at time ≤ ... 
  have key : ∀ q q' : Fin N, q ∈ B → q' ∈ B → fm B q = fm B q' → Wk B q.val = Wk B q'.val →
      q.val < q'.val → False := by
    intro q q' hq hq' e lev hlt
    by_cases h : ret B q
    · obtain ⟨h1, h2, h3, h4⟩ := fm_ret_facts B q hq h
      by_cases h' : ret B q'
      · obtain ⟨h1', _, _, _⟩ := fm_ret_facts B q' hq' h'
        exact h4 q'.val hlt (by omega) lev.symm
      · obtain ⟨g1, _, g3, _⟩ := fm_left_facts B q' hq' hm h'
        exact g3 q.val (by omega) lev
    · exact h ⟨q'.val, hlt, q'.2.le, lev.symm⟩
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact key p p' hp hp' e lev hlt
  · exact key p' p hp' hp e.symm lev.symm hlt

def Ev (B : Finset (Fin N)) (a b j : ℕ) : Prop := ∃ i, a ≤ i ∧ i ≤ b ∧ (j : ℤ) ≤ Wk B b - Wk B i

lemma cross_card (B : Finset (Fin N)) (hm : 2 * B.card ≤ N) (k : ℕ) (hk : k ≤ N) :
    (B.filter (fun p => ¬((p.val < k) ↔ (fm B p < k)))).card ≤
      ((Finset.Icc 1 B.card).filter (fun j => Ev B 0 k j)).card +
      ((Finset.Icc 1 B.card).filter (fun j => Ev B k N j)).card := by
  set S1 := B.filter (fun p => p.val < k ∧ ∀ r, p.val < r → r ≤ k → Wk B r ≠ Wk B p.val)
  set S2 := B.filter (fun p => k ≤ p.val ∧ ¬ ret B p)
  have hsub : B.filter (fun p => ¬((p.val < k) ↔ (fm B p < k))) ⊆ S1 ∪ S2 := by
    intro p hpm
    rw [Finset.mem_filter] at hpm
    obtain ⟨hp, hc⟩ := hpm
    rw [Finset.mem_union]
    by_cases h : ret B p
    · left
      obtain ⟨h1, h2, h3, h4⟩ := fm_ret_facts B p hp h
      have hpk : p.val < k := by
        by_contra hh; apply hc; constructor <;> intro <;> omega
      have hkf : k ≤ fm B p := by
        by_contra hh; apply hc; constructor <;> intro <;> omega
      rw [Finset.mem_filter]
      exact ⟨hp, hpk, fun r hr1 hr2 => h4 r hr1 (by omega)⟩
    · right
      obtain ⟨h1, _, _, _⟩ := fm_left_facts B p hp hm h
      have hkp : k ≤ p.val := by
        by_contra hh; apply hc; constructor <;> intro <;> omega
      rw [Finset.mem_filter]
      exact ⟨hp, hkp, h⟩
  have c1 : S1.card ≤ ((Finset.Icc 1 B.card).filter (fun j => Ev B 0 k j)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (Wk B k - Wk B p.val).toNat)
    · intro p hpS
      have hpS' := Finset.mem_filter.mp (Finset.mem_coe.mp hpS)
      obtain ⟨hp, hpk, hnr⟩ := hpS'
      have hgt := no_return_above B p hp k hk hnr k hpk le_rfl
      have hle := Wk_diff_le B p.val k hpk.le
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, p.val, Nat.zero_le _, hpk.le, by omega⟩
    · intro p hpS p' hpS' e
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hpS)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hpS')
      have g1 := no_return_above B p h1.1 k hk h1.2.2 k h1.2.1 le_rfl
      have g2 := no_return_above B p' h2.1 k hk h2.2.2 k h2.2.1 le_rfl
      simp only at e
      have lev : Wk B p.val = Wk B p'.val := by omega
      by_contra hne
      have hne' : p.val ≠ p'.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact h1.2.2 p'.val hlt h2.2.1.le lev.symm
      · exact h2.2.2 p.val hlt h1.2.1.le lev
  have c2 : S2.card ≤ ((Finset.Icc 1 B.card).filter (fun j => Ev B k N j)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (Wk B N - Wk B p.val).toNat)
    · intro p hpS
      have hpS' := Finset.mem_filter.mp (Finset.mem_coe.mp hpS)
      obtain ⟨hp, hkp, hnr⟩ := hpS'
      have hnr' : ∀ r, p.val < r → r ≤ N → Wk B r ≠ Wk B p.val := by
        intro r h1 h2 h3; exact hnr ⟨r, h1, h2, h3⟩
      have hgt := no_return_above B p hp N le_rfl hnr' N p.2 le_rfl
      have hle := Wk_diff_le B p.val N p.2.le
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, p.val, hkp, p.2.le, by omega⟩
    · intro p hpS p' hpS' e
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hpS)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hpS')
      have hnr1 : ∀ r, p.val < r → r ≤ N → Wk B r ≠ Wk B p.val := by
        intro r a b c; exact h1.2.2 ⟨r, a, b, c⟩
      have hnr2 : ∀ r, p'.val < r → r ≤ N → Wk B r ≠ Wk B p'.val := by
        intro r a b c; exact h2.2.2 ⟨r, a, b, c⟩
      have g1 := no_return_above B p h1.1 N le_rfl hnr1 N p.2 le_rfl
      have g2 := no_return_above B p' h2.1 N le_rfl hnr2 N p'.2 le_rfl
      simp only at e
      have lev : Wk B p.val = Wk B p'.val := by omega
      by_contra hne
      have hne' : p.val ≠ p'.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact hnr1 p'.val hlt p'.2.le lev.symm
      · exact hnr2 p.val hlt p.2.le lev
  calc _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add c1 c2

end Match

section Refl
open Classical

variable {N : ℕ}

noncomputable def gR (B : Finset (Fin N)) (a b j : ℕ) : ℕ :=
  Nat.findGreatest (fun i => a ≤ i ∧ (j : ℤ) ≤ Wk B b - Wk B i) b

noncomputable def phiR (B : Finset (Fin N)) (a b j : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun q => (q ∈ B ↔ (gR B a b j ≤ q.val ∧ q.val < b)))

lemma gR_facts (B : Finset (Fin N)) (a b j : ℕ) (hj : 1 ≤ j) (hb : b ≤ N) (hE : Ev B a b j) :
    a ≤ gR B a b j ∧ gR B a b j < b ∧ Wk B b - Wk B (gR B a b j) = j := by
  obtain ⟨i, h1, h2, h3⟩ := hE
  have sp := Nat.findGreatest_spec (P := fun i => a ≤ i ∧ (j : ℤ) ≤ Wk B b - Wk B i) h2 ⟨h1, h3⟩
  have hle := Nat.findGreatest_le (P := fun i => a ≤ i ∧ (j : ℤ) ≤ Wk B b - Wk B i) b
  unfold gR
  set g := Nat.findGreatest (fun i => a ≤ i ∧ (j : ℤ) ≤ Wk B b - Wk B i) b with hg
  have hlt : g < b := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; have := sp.2; rw [h] at this; simp at this; omega
  refine ⟨sp.1, hlt, ?_⟩
  have hng := Nat.findGreatest_is_greatest (P := fun i => a ≤ i ∧ (j : ℤ) ≤ Wk B b - Wk B i)
    (show g < g + 1 by omega) (show g + 1 ≤ b by omega)
  simp only [not_and, not_le] at hng
  have := hng (by omega)
  rcases Wk_step B g (by omega) with h | h <;> [skip; skip] <;> have := sp.2 <;> omega

lemma phiR_diff (B : Finset (Fin N)) (a b j i : ℕ) (hi : gR B a b j ≤ i) (hib : i ≤ b) :
    Wk (phiR B a b j) b - Wk (phiR B a b j) i = Wk B b - Wk B i := by
  rw [Wk_diff _ _ _ hib, Wk_diff _ _ _ hib]
  apply Finset.sum_congr rfl; intro q _
  split_ifs with hq
  · unfold sg phiR
    have : q ∈ Finset.univ.filter (fun q => (q ∈ B ↔ (gR B a b j ≤ q.val ∧ q.val < b))) ↔ q ∈ B := by
      rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.mpr ⟨by omega, hq.2⟩
      · intro h; exact ⟨fun _ => ⟨by omega, hq.2⟩, fun _ => h⟩
    simp only [this]
  · rfl

lemma gR_phi (B : Finset (Fin N)) (a b j : ℕ) (hj : 1 ≤ j) (hb : b ≤ N) (hE : Ev B a b j) :
    gR (phiR B a b j) a b j = gR B a b j := by
  obtain ⟨g1, g2, g3⟩ := gR_facts B a b j hj hb hE
  set g := gR B a b j with hg
  have hP : a ≤ g ∧ (j : ℤ) ≤ Wk (phiR B a b j) b - Wk (phiR B a b j) g := by
    refine ⟨g1, ?_⟩; rw [phiR_diff B a b j g le_rfl g2.le]; omega
  have hge : g ≤ gR (phiR B a b j) a b j := Nat.le_findGreatest g2.le hP
  have hE' : Ev (phiR B a b j) a b j := ⟨g, g1, g2.le, hP.2⟩
  obtain ⟨g1', g2', g3'⟩ := gR_facts (phiR B a b j) a b j hj hb hE'
  set g' := gR (phiR B a b j) a b j
  have hP' : a ≤ g' ∧ (j : ℤ) ≤ Wk B b - Wk B g' := by
    refine ⟨g1', ?_⟩; rw [← phiR_diff B a b j g' hge g2'.le]; omega
  have : g' ≤ g := Nat.le_findGreatest g2'.le hP'
  omega

lemma phiR_card (B : Finset (Fin N)) (a b j : ℕ) (hj : 1 ≤ j) (hb : b ≤ N) (hE : Ev B a b j) :
    ((phiR B a b j).card : ℤ) = N - B.card + j := by
  obtain ⟨g1, g2, g3⟩ := gR_facts B a b j hj hb hE
  have h1 := sum_sg (phiR B a b j)
  have h2 := sum_sg B
  have hd := Wk_diff B (gR B a b j) b g2.le
  have e : ∀ q : Fin N, sg (phiR B a b j) q =
      2 * (if gR B a b j ≤ q.val ∧ q.val < b then sg B q else 0) - sg B q := by
    intro q
    simp only [sg, phiR, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hw : gR B a b j ≤ q.val ∧ q.val < b <;> by_cases hq : q ∈ B <;> simp [hw, hq]
  simp_rw [e] at h1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hd, g3, h2] at h1
  linarith

lemma refl_count (m a b j : ℕ) (hj : 1 ≤ j) (hb : b ≤ N) :
    ((Finset.powersetCard m (Finset.univ : Finset (Fin N))).filter (fun B => Ev B a b j)).card ≤
      N.choose (m - j) := by
  by_cases hmN : m ≤ N
  swap
  · rw [Finset.powersetCard_eq_empty.mpr (by simpa using hmN)]; simp
  calc _ ≤ (Finset.powersetCard (N - m + j) (Finset.univ : Finset (Fin N))).card := by
        apply Finset.card_le_card_of_injOn (fun B => phiR B a b j)
        · intro B hB
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hB
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          show (phiR B a b j).card = N - m + j
          have := phiR_card B a b j hj hb hB.2
          have hm : B.card ≤ N := by
            have := Finset.card_le_univ B; simpa using this
          rw [hB.1.2] at this hm
          omega
        · intro B hB B' hB' e
          rw [Finset.mem_coe, Finset.mem_filter] at hB hB'
          have hg : gR B a b j = gR B' a b j := by
            rw [← gR_phi B a b j hj hb hB.2, ← gR_phi B' a b j hj hb hB'.2]
            simp only at e; rw [e]
          simp only at e
          ext q
          have h1 : q ∈ phiR B a b j ↔ q ∈ phiR B' a b j := by rw [e]
          unfold phiR at h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
          rw [hg] at h1
          tauto
    _ = N.choose (N - m + j) := by simp
    _ ≤ N.choose (m - j) := by
        by_cases hjm : j ≤ m
        · rw [Nat.choose_symm_of_eq_add (show N = (N - m + j) + (m - j) by omega)]
        · rw [Nat.choose_eq_zero_of_lt (show N < N - m + j by omega)]; exact Nat.zero_le _

end Refl

section SumC
open Classical

variable {N : ℕ}

lemma sum_cross (m k : ℕ) (hk : k ≤ N) (hm : 2 * m ≤ N) :
    ∑ B ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
      (B.filter (fun p => ¬((p.val < k) ↔ (fm B p < k)))).card ≤
      ∑ j ∈ Finset.Icc 1 m, 2 * N.choose (m - j) := by
  set P := Finset.powersetCard m (Finset.univ : Finset (Fin N))
  have h1 : ∀ B ∈ P, (B.filter (fun p => ¬((p.val < k) ↔ (fm B p < k)))).card ≤
      ∑ j ∈ Finset.Icc 1 m, ((if Ev B 0 k j then 1 else 0) + (if Ev B k N j then 1 else 0)) := by
    intro B hB
    rw [Finset.mem_powersetCard] at hB
    have := cross_card B (by rw [hB.2]; exact hm) k hk
    rw [hB.2] at this
    rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
    exact this
  calc _ ≤ ∑ B ∈ P, ∑ j ∈ Finset.Icc 1 m, ((if Ev B 0 k j then 1 else 0) + (if Ev B k N j then 1 else 0)) :=
        Finset.sum_le_sum h1
    _ = ∑ j ∈ Finset.Icc 1 m, ((P.filter (fun B => Ev B 0 k j)).card + (P.filter (fun B => Ev B k N j)).card) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
    _ ≤ _ := by
        apply Finset.sum_le_sum; intro j hj
        rw [Finset.mem_Icc] at hj
        have a1 : (P.filter (fun B => Ev B 0 k j)).card ≤ N.choose (m - j) :=
          refl_count (N := N) m 0 k j hj.1 hk
        have a2 : (P.filter (fun B => Ev B k N j)).card ≤ N.choose (m - j) :=
          refl_count (N := N) m k N j hj.1 le_rfl
        omega

end SumC

section Anal
open Classical

variable {N : ℕ}

noncomputable def fN (B : Finset (Fin N)) (p : Fin N) : Fin N := if h : fm B p < N then ⟨fm B p, h⟩ else p

lemma fN_val (B : Finset (Fin N)) (p : Fin N) (hp : p ∈ B) (hm : 2 * B.card ≤ N) :
    (fN B p).val = fm B p := by
  unfold fN; rw [dif_pos (fm_lt B p hp hm)]

lemma kcount (v : Fin N → ℝ) (hv : Monotone v) (t : ℝ) (p : Fin N) :
    v p ≤ t ↔ p.val < (Finset.univ.filter (fun q => v q ≤ t)).card := by
  constructor
  · intro hp
    have : Finset.Iic p ⊆ Finset.univ.filter (fun q => v q ≤ t) := by
      intro q hq
      rw [Finset.mem_Iic] at hq
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, le_trans (hv hq) hp⟩
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro hp
    by_contra hc
    push Not at hc
    have : Finset.univ.filter (fun q => v q ≤ t) ⊆ Finset.Iio p := by
      intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_Iio]
      by_contra hpq
      push Not at hpq
      have := hv hpq
      linarith [hq.2]
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

lemma ind_eq_k (v : Fin N → ℝ) (hv : Monotone v) (t : ℝ) (p : Fin N) :
    ind (v p) t = if p.val < (Finset.univ.filter (fun q => v q ≤ t)).card then 1 else 0 := by
  unfold ind
  by_cases h : v p ≤ t
  · rw [if_pos h, if_pos ((kcount v hv t p).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((kcount v hv t p).mpr h'))]

lemma cross_sum_eq (v : Fin N → ℝ) (hv : Monotone v) (B : Finset (Fin N)) (hm : 2 * B.card ≤ N) (t : ℝ) :
    ∑ p ∈ B, |ind (v p) t - ind (v (fN B p)) t| =
      ((B.filter (fun p => ¬((p.val < (Finset.univ.filter (fun q => v q ≤ t)).card) ↔
        (fm B p < (Finset.univ.filter (fun q => v q ≤ t)).card)))).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl; intro p hp
  rw [ind_eq_k v hv t p, ind_eq_k v hv t (fN B p), fN_val B p hp hm]
  set k := (Finset.univ.filter (fun q => v q ≤ t)).card
  by_cases h1 : p.val < k <;> by_cases h2 : fm B p < k <;> simp [h1, h2]

lemma Fin_card_filter_le (S : Finset (Fin N)) : S.card ≤ N := by
  have := Finset.card_le_univ S; simpa using this

lemma total_v (m : ℕ) (hm : 2 * m ≤ N) (v : Fin N → ℝ) (hv : Monotone v)
    (hv01 : ∀ p, v p ∈ Set.Icc (0:ℝ) 1) :
    ∑ B ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), ∑ p ∈ B, |v p - v (fN B p)| ≤
      ∑ j ∈ Finset.Icc 1 m, 2 * (N.choose (m - j) : ℝ) := by
  set P := Finset.powersetCard m (Finset.univ : Finset (Fin N))
  have hint : ∀ B ∈ P, ∀ p ∈ B, Integrable (fun t => |ind (v p) t - ind (v (fN B p)) t|) unif :=
    fun B _ p _ => abs_ind_sub_integrable _ _
  calc ∑ B ∈ P, ∑ p ∈ B, |v p - v (fN B p)|
      = ∑ B ∈ P, ∑ p ∈ B, ∫ t, |ind (v p) t - ind (v (fN B p)) t| ∂unif := by
        apply Finset.sum_congr rfl; intro B _; apply Finset.sum_congr rfl; intro p _
        exact abs_eq_int _ _ (hv01 _) (hv01 _)
    _ = ∫ t, ∑ B ∈ P, ∑ p ∈ B, |ind (v p) t - ind (v (fN B p)) t| ∂unif := by
        rw [integral_finsetSum _ (fun B hB => integrable_finsetSum _ (fun p hp => hint B hB p hp))]
        apply Finset.sum_congr rfl; intro B hB
        rw [integral_finsetSum _ (fun p hp => hint B hB p hp)]
    _ ≤ ∫ _t, ∑ j ∈ Finset.Icc 1 m, 2 * (N.choose (m - j) : ℝ) ∂unif := by
        apply integral_mono (integrable_finsetSum _ (fun B hB => integrable_finsetSum _
          (fun p hp => hint B hB p hp))) (integrable_const _)
        intro t
        simp only
        have hc : ∀ B ∈ P, ∑ p ∈ B, |ind (v p) t - ind (v (fN B p)) t| =
            ((B.filter (fun p => ¬((p.val < (Finset.univ.filter (fun q => v q ≤ t)).card) ↔
              (fm B p < (Finset.univ.filter (fun q => v q ≤ t)).card)))).card : ℝ) := by
          intro B hB
          rw [Finset.mem_powersetCard] at hB
          exact cross_sum_eq v hv B (by rw [hB.2]; exact hm) t
        rw [Finset.sum_congr rfl hc]
        have := sum_cross (N := N) m (Finset.univ.filter (fun q => v q ≤ t)).card
          (Fin_card_filter_le _) hm
        exact_mod_cast this
    _ = ∑ j ∈ Finset.Icc 1 m, 2 * (N.choose (m - j) : ℝ) := by simp

end Anal

section CostP
open Classical

lemma cost_perm {m n : ℕ} (h : m ≤ n) (u : Fin (m + n) → ℝ) (π σ : Equiv.Perm (Fin (m + n)))
    (B T : Finset (Fin (m + n))) (hB : B.card = m) (hT : ∀ p, σ p ∈ T ↔ p ∈ B)
    (hπ1 : ∀ i, π (Fin.castAdd n i) ∈ T) (hπ2 : ∀ j, π (Fin.natAdd m j) ∉ T) :
    matchingCost (fun i => u (π (Fin.castAdd n i))) (fun j => u (π (Fin.natAdd m j))) ≤
      ∑ p ∈ B, |u (σ p) - u (σ (fN B p))| := by
  have hm : 2 * B.card ≤ m + n := by omega
  set pI : Fin m → Fin (m + n) := fun i => σ.symm (π (Fin.castAdd n i)) with hpI
  have hpB : ∀ i, pI i ∈ B := by
    intro i; rw [← hT]; simp only [hpI, Equiv.apply_symm_apply]; exact hπ1 i
  have hqB : ∀ i, fN B (pI i) ∉ B := by
    intro i hc
    apply fm_notin B (pI i) (hpB i) hm
    have : fN B (pI i) = ⟨fm B (pI i), fm_lt B (pI i) (hpB i) hm⟩ := Fin.ext (fN_val B _ (hpB i) hm)
    rw [← this]; exact hc
  set c : Fin m → Fin (m + n) := fun i => π.symm (σ (fN B (pI i))) with hc
  have hcm : ∀ i, m ≤ (c i).val := by
    intro i
    by_contra hlt
    push Not at hlt
    have e1 : c i = Fin.castAdd n ⟨(c i).val, hlt⟩ := Fin.ext (by simp)
    have := hπ1 ⟨(c i).val, hlt⟩
    rw [← e1] at this
    simp only [hc, Equiv.apply_symm_apply] at this
    exact hqB i ((hT _).mp this)
  have hlt : ∀ i : Fin m, (c i).val - m < n := by
    intro i; have := (c i).2; have := i.2; omega
  let e : Fin m → Fin n := fun i => ⟨(c i).val - m, hlt i⟩
  have hne : ∀ i, Fin.natAdd m (e i) = c i := by
    intro i; apply Fin.ext; simp only [Fin.natAdd, e]; have := hcm i; omega
  have einj : Function.Injective e := by
    intro i i' hii
    have h1 : c i = c i' := by rw [← hne, ← hne, hii]
    simp only [hc, EmbeddingLike.apply_eq_iff_eq] at h1
    have h2 : fm B (pI i) = fm B (pI i') := by
      rw [← fN_val B _ (hpB i) hm, ← fN_val B _ (hpB i') hm, h1]
    have h3 := fm_inj B hm _ _ (hpB i) (hpB i') h2
    simp only [hpI, EmbeddingLike.apply_eq_iff_eq] at h3
    exact Fin.castAdd_injective m n h3
  refine le_trans (matchingCost_le _ _ ⟨e, einj⟩) (le_of_eq ?_)
  simp only [Function.Embedding.coeFn_mk]
  apply Finset.sum_bij (fun i _ => pI i)
  · intro i _; exact hpB i
  · intro i _ i' _ hii
    simp only [hpI, EmbeddingLike.apply_eq_iff_eq] at hii
    exact Fin.castAdd_injective m n hii
  · intro p hp
    have hpT := (hT p).mpr hp
    set d := π.symm (σ p)
    have hdm : d.val < m := by
      by_contra hge
      push Not at hge
      have e1 : d = Fin.natAdd m ⟨d.val - m, by have := d.2; omega⟩ := Fin.ext (by simp; omega)
      have := hπ2 ⟨d.val - m, by have := d.2; omega⟩
      rw [← e1] at this
      simp only [d, Equiv.apply_symm_apply] at this
      exact this hpT
    refine ⟨⟨d.val, hdm⟩, Finset.mem_univ _, ?_⟩
    have e1 : Fin.castAdd n ⟨d.val, hdm⟩ = d := Fin.ext (by simp)
    simp only [hpI, e1, d, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · intro i _
    rw [hne i]
    simp only [hc, hpI, Equiv.apply_symm_apply]

end CostP

section Final
open Classical

lemma exists_perm {m n : ℕ} (T : Finset (Fin (m + n))) (hT : T.card = m) :
    ∃ π : Equiv.Perm (Fin (m + n)), (∀ i, π (Fin.castAdd n i) ∈ T) ∧ (∀ j, π (Fin.natAdd m j) ∉ T) := by
  have c1 : Fintype.card {x // x ∈ T} = m := by simp [hT]
  have c2 : Fintype.card {x // ¬ (x ∈ T)} = n := by
    rw [Fintype.card_subtype_compl, c1]; simp
  let eT : Fin m ≃ {x // x ∈ T} := (Fintype.equivFinOfCardEq c1).symm
  let eTc : Fin n ≃ {x // ¬ (x ∈ T)} := (Fintype.equivFinOfCardEq c2).symm
  refine ⟨(finSumFinEquiv.symm.trans (Equiv.sumCongr eT eTc)).trans (Equiv.sumCompl (fun x => x ∈ T)), ?_, ?_⟩
  · intro i
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (eT i).2
  · intro j
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact (eTc j).2

lemma mp_perm {N : ℕ} (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun u : Fin N → ℝ => fun c => u (π c))
      (Measure.pi fun _ => unif) (Measure.pi fun _ => unif) := by
  have := measurePreserving_piCongrLeft (α := fun _ : Fin N => ℝ) (fun _ => unif) π.symm
  convert this using 1
  funext u c
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp

end Final

lemma int_perm {N : ℕ} (π : Equiv.Perm (Fin N)) (G : (Fin N → ℝ) → ℝ) :
    ∫ u, G (fun c => u (π c)) ∂(Measure.pi fun _ : Fin N => unif) =
      ∫ u, G u ∂(Measure.pi fun _ : Fin N => unif) := by
  have he : MeasurableEmbedding (fun u : Fin N → ℝ => fun c => u (π c)) := by
    have := (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) π.symm).measurableEmbedding
    convert this using 1
    funext u c
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  exact (mp_perm π).integral_comp he G

/-- The random-walk-bridge upper bound. -/
lemma bridge_upper {m n : ℕ} (h : m ≤ n) : expectedCost m n ≤ bridgeBound m n := by
  classical
  rw [expectedCost_eq]
  set μ := (Measure.pi fun _ : Fin (m + n) => unif) with hμ
  set G : (Fin (m + n) → ℝ) → ℝ := fun u =>
    matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j)) with hG
  set P := Finset.powersetCard m (Finset.univ : Finset (Fin (m + n))) with hP
  let πF : Finset (Fin (m + n)) → Equiv.Perm (Fin (m + n)) := fun T =>
    if hT : T.card = m then Classical.choose (exists_perm T hT) else 1
  have πF1 : ∀ T, T.card = m → ∀ i, πF T (Fin.castAdd n i) ∈ T := by
    intro T hT i; simp only [πF, dif_pos hT]; exact (Classical.choose_spec (exists_perm T hT)).1 i
  have πF2 : ∀ T, T.card = m → ∀ j, πF T (Fin.natAdd m j) ∉ T := by
    intro T hT j; simp only [πF, dif_pos hT]; exact (Classical.choose_spec (exists_perm T hT)).2 j
  set K : ℝ := ∑ j ∈ Finset.Icc 1 m, 2 * ((m + n).choose (m - j) : ℝ) with hK
  have hGi : Integrable G μ := cost_integrable h
  have hint : ∀ π : Equiv.Perm (Fin (m + n)), Integrable (fun u => G (fun c => u (π c))) μ :=
    fun π => (mp_perm π).integrable_comp_of_integrable hGi
  have heq : ∀ π : Equiv.Perm (Fin (m + n)), ∫ u, G (fun c => u (π c)) ∂μ = ∫ u, G u ∂μ :=
    fun π => int_perm π G
  haveI : IsProbabilityMeasure unif := ⟨by simp [unif]⟩
  have hpt : ∀ᵐ u ∂μ, ∑ T ∈ P, G (fun c => u (πF T c)) ≤ K := by
    filter_upwards [ae_cube (N := m + n)] with u hu
    set σ := Tuple.sort u
    have hv : Monotone (fun p => u (σ p)) := Tuple.monotone_sort u
    have hv01 : ∀ p, u (σ p) ∈ Set.Icc (0:ℝ) 1 := fun p => hu _
    have step : ∀ T ∈ P, G (fun c => u (πF T c)) ≤
        ∑ p ∈ T.map σ.symm.toEmbedding, |u (σ p) - u (σ (fN (T.map σ.symm.toEmbedding) p))| := by
      intro T hT
      have hTc : T.card = m := (Finset.mem_powersetCard.mp hT).2
      exact cost_perm h u (πF T) σ (T.map σ.symm.toEmbedding) T (by simp [hTc])
        (fun p => by rw [Finset.mem_map_equiv]; simp) (πF1 T hTc) (πF2 T hTc)
    refine le_trans (Finset.sum_le_sum step) ?_
    have hre : ∑ T ∈ P, ∑ p ∈ T.map σ.symm.toEmbedding,
        |u (σ p) - u (σ (fN (T.map σ.symm.toEmbedding) p))| =
        ∑ B ∈ P, ∑ p ∈ B, |u (σ p) - u (σ (fN B p))| := by
      apply Finset.sum_nbij' (fun T => T.map σ.symm.toEmbedding) (fun B => B.map σ.toEmbedding)
      · intro T hT
        have hT' : T.card = m := by
          first
          | exact (Finset.mem_powersetCard.mp hT).2
          | exact (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).2
        have hgoal : T.map σ.symm.toEmbedding ∈ P := Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT'⟩
        first | exact hgoal | exact Finset.mem_coe.mpr hgoal
      · intro T hT
        have hT' : T.card = m := by
          first
          | exact (Finset.mem_powersetCard.mp hT).2
          | exact (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).2
        have hgoal : T.map σ.toEmbedding ∈ P := Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hT'⟩
        first | exact hgoal | exact Finset.mem_coe.mpr hgoal
      · intro T _; simp [Finset.map_map]
      · intro T _; simp [Finset.map_map]
      · intro T _; rfl
    rw [hre, hK]
    exact total_v (N := m + n) m (by omega) _ hv hv01
  have hsum : ((m + n).choose m : ℝ) * ∫ u, G u ∂μ = ∫ u, ∑ T ∈ P, G (fun c => u (πF T c)) ∂μ := by
    rw [integral_finsetSum _ (fun T _ => hint (πF T))]
    simp_rw [heq]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle : ∫ u, ∑ T ∈ P, G (fun c => u (πF T c)) ∂μ ≤ K := by
    calc _ ≤ ∫ _u, K ∂μ := integral_mono_ae (integrable_finsetSum _ (fun T _ => hint (πF T)))
          (integrable_const _) hpt
      _ = K := by simp
  have hC : (0:ℝ) < ((m + n).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have e : K = 2 * ∑ j ∈ Finset.Icc 1 m, ((m + n).choose (m - j) : ℝ) := by rw [hK, Finset.mul_sum]
  unfold bridgeBound
  rw [← Finset.sum_div, mul_div_assoc', le_div_iff₀ hC, ← e]
  have : (∫ u, G u ∂μ) * ((m + n).choose m : ℝ) = ((m + n).choose m : ℝ) * ∫ u, G u ∂μ := mul_comm _ _
  linarith

end OMA.S_mo_484411

-- Step proof (proverF2s for @YevhenDiachenko0): the copied bound expectedCost <= bridgeBound.
theorem OMA.solution : OMA.R_mo_484411_R1.H3 := by
  intro m n h _
  exact OMA.S_mo_484411.bridge_upper h
