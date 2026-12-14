import OMAStatements.S_mo_239529

open OMA.S_mo_239529

namespace OMA.P_mo_239529

open Finset

def esym {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) (z : α → ℝ) : ℝ :=
  ∑ T ∈ S.powersetCard m, ∏ i ∈ T, z i

lemma esym_zero {α : Type*} [DecidableEq α] (S : Finset α) (z : α → ℝ) :
    esym S 0 z = 1 := by
  simp [esym]

lemma esym_one {α : Type*} [DecidableEq α] (S : Finset α) (z : α → ℝ) :
    esym S 1 z = ∑ i ∈ S, z i := by
  simp [esym, powersetCard_one]

lemma esym_pos {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) (z : α → ℝ)
    (hm : m ≤ S.card) (hz : ∀ i ∈ S, 0 < z i) : 0 < esym S m z := by
  apply Finset.sum_pos
  · intro T hT
    rw [mem_powersetCard] at hT
    exact Finset.prod_pos fun i hi => hz i (hT.1 hi)
  · exact powersetCard_nonempty.mpr hm

lemma esym_smul {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) (c : ℝ) (z : α → ℝ) :
    esym S m (fun i => c * z i) = c ^ m * esym S m z := by
  simp only [esym, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [mem_powersetCard] at hT
  rw [Finset.prod_mul_distrib, Finset.prod_const, hT.2]

lemma esym_pascal {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) (z : α → ℝ)
    {i : α} (hi : i ∈ S) :
    esym S (m + 1) z = esym (S.erase i) (m + 1) z + z i * esym (S.erase i) m z := by
  unfold esym
  conv_lhs => rw [← insert_erase hi, powersetCard_succ_insert (notMem_erase i S)]
  rw [Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [mem_powersetCard] at hT
      have hiT : i ∉ T := fun h => notMem_erase i S (hT.1 h)
      rw [Finset.prod_insert hiT]
    · intro A hA B hB hAB
      simp only [mem_coe, mem_powersetCard] at hA hB
      have hiA : i ∉ A := fun h => notMem_erase i S (hA.1 h)
      have hiB : i ∉ B := fun h => notMem_erase i S (hB.1 h)
      have := congrArg (fun X => X.erase i) hAB
      simpa [erase_insert hiA, erase_insert hiB] using this
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rw [mem_powersetCard] at hT1
    rw [mem_image] at hT2
    rcases hT2 with ⟨A, _, rfl⟩
    exact notMem_erase i S (hT1.1 (mem_insert_self i A))

lemma esym_euler {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) (z : α → ℝ) :
    ((m + 1 : ℕ) : ℝ) * esym S (m + 1) z = ∑ i ∈ S, z i * esym (S.erase i) m z := by
  have hL : ((m + 1 : ℕ) : ℝ) * esym S (m + 1) z =
      ∑ T ∈ S.powersetCard (m + 1), ∑ _i ∈ T, ∏ j ∈ T, z j := by
    rw [esym, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [mem_powersetCard] at hT
    rw [Finset.sum_const, nsmul_eq_mul, hT.2]
  rw [hL]
  have h1 : (∑ T ∈ S.powersetCard (m + 1), ∑ _i ∈ T, ∏ j ∈ T, z j) =
      ∑ T ∈ S.powersetCard (m + 1), ∑ i ∈ S, if i ∈ T then ∏ j ∈ T, z j else 0 := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [mem_powersetCard] at hT
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT.1]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter]
  have hfilt : (S.powersetCard (m + 1)).filter (fun T => i ∈ T) =
      ((S.erase i).powersetCard m).image (insert i) := by
    ext T
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hTS, hTcard⟩, hiT⟩
      refine ⟨T.erase i, ⟨?_, ?_⟩, insert_erase hiT⟩
      · exact erase_subset_erase i hTS
      · rw [card_erase_of_mem hiT, hTcard]; rfl
    · rintro ⟨A, ⟨hAS, hAcard⟩, rfl⟩
      have hiA : i ∉ A := fun h => notMem_erase i S (hAS h)
      refine ⟨⟨insert_subset hi (hAS.trans (erase_subset i S)), ?_⟩, mem_insert_self i A⟩
      rw [card_insert_of_notMem hiA, hAcard]
  rw [hfilt, Finset.sum_image]
  · rw [esym, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [mem_powersetCard] at hA
    have hiA : i ∉ A := fun h => notMem_erase i S (hA.1 h)
    rw [Finset.prod_insert hiA]
  · intro A hA B hB hAB
    simp only [mem_coe, mem_powersetCard] at hA hB
    have hiA : i ∉ A := fun h => notMem_erase i S (hA.1 h)
    have hiB : i ∉ B := fun h => notMem_erase i S (hB.1 h)
    have := congrArg (fun X => X.erase i) hAB
    simpa [erase_insert hiA, erase_insert hiB] using this

noncomputable def eRatio {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) (z : α → ℝ) : ℝ :=
  esym S m z / esym S (m - 1) z

lemma eRatio_pos {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) (z : α → ℝ)
    (hm : m ≤ S.card) (hz : ∀ i ∈ S, 0 < z i) : 0 < eRatio S m z :=
  div_pos (esym_pos S m z hm hz) (esym_pos S (m - 1) z (Nat.sub_le m 1 |>.trans hm) hz)

lemma harmonic_superadd {a₁ a₂ b₁ b₂ b : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₁ + b₂ ≤ b) :
    a₁ * b₁ / (a₁ + b₁) + a₂ * b₂ / (a₂ + b₂) ≤ (a₁ + a₂) * b / ((a₁ + a₂) + b) := by
  have h1 : a₁ * b₁ / (a₁ + b₁) + a₂ * b₂ / (a₂ + b₂) ≤
      (a₁ + a₂) * (b₁ + b₂) / ((a₁ + a₂) + (b₁ + b₂)) := by
    rw [div_add_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  have h2 : (a₁ + a₂) * (b₁ + b₂) / ((a₁ + a₂) + (b₁ + b₂)) ≤
      (a₁ + a₂) * b / ((a₁ + a₂) + b) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hdiff : (a₁ + a₂) * b * ((a₁ + a₂) + (b₁ + b₂)) -
        (a₁ + a₂) * (b₁ + b₂) * ((a₁ + a₂) + b) = (a₁ + a₂) ^ 2 * (b - (b₁ + b₂)) := by ring
    have hnn : 0 ≤ (a₁ + a₂) ^ 2 * (b - (b₁ + b₂)) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  exact h1.trans h2

lemma eRatio_recurrence {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) (z : α → ℝ)
    (hm : 1 ≤ m) (hS : m + 1 ≤ S.card) (hz : ∀ i ∈ S, 0 < z i) :
    ((m + 1 : ℕ) : ℝ) * eRatio S (m + 1) z =
      ∑ i ∈ S, z i * eRatio (S.erase i) m z / (z i + eRatio (S.erase i) m z) := by
  have hden : esym S m z ≠ 0 := (esym_pos S m z (Nat.le_of_succ_le hS) hz).ne'
  rw [eRatio, Nat.add_sub_cancel, mul_div_assoc', esym_euler, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hcard : m ≤ (S.erase i).card := by
    rw [card_erase_of_mem hi]; omega
  have hzi : 0 < z i := hz i hi
  have hz' : ∀ j ∈ S.erase i, 0 < z j := fun j hj => hz j (mem_of_mem_erase hj)
  have he1 : 0 < esym (S.erase i) m z := esym_pos (S.erase i) m z hcard hz'
  have he0 : 0 < esym (S.erase i) (m - 1) z :=
    esym_pos (S.erase i) (m - 1) z ((Nat.sub_le m 1).trans hcard) hz'
  have hpas : esym S m z = esym (S.erase i) m z + z i * esym (S.erase i) (m - 1) z := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simpa using esym_pascal S m' z hi
  rw [hpas, eRatio]
  have hsum_pos : 0 < z i + esym (S.erase i) m z / esym (S.erase i) (m - 1) z := by positivity
  have hsum_pos2 : 0 < esym (S.erase i) m z + z i * esym (S.erase i) (m - 1) z := by positivity
  field_simp [he0.ne', hsum_pos.ne', hsum_pos2.ne']
  ring

lemma eRatio_superadd {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ), 1 ≤ m → ∀ (S : Finset α), m ≤ S.card →
      ∀ (z w : α → ℝ), (∀ i ∈ S, 0 < z i) → (∀ i ∈ S, 0 < w i) →
        eRatio S m z + eRatio S m w ≤ eRatio S m (fun i => z i + w i) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro S _ z w _ _
      simp only [Nat.zero_add, eRatio, Nat.sub_self, esym_zero, div_one, esym_one,
        Finset.sum_add_distrib, le_refl]
    | succ m' =>
      intro S hS z w hz hw
      have hm1 : 1 ≤ m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
      have hzw : ∀ i ∈ S, 0 < z i + w i := fun i hi => add_pos (hz i hi) (hw i hi)
      have hrec_z := eRatio_recurrence S (m' + 1) z hm1 hS hz
      have hrec_w := eRatio_recurrence S (m' + 1) w hm1 hS hw
      have hrec_zw := eRatio_recurrence S (m' + 1) (fun i => z i + w i) hm1 hS hzw
      have hpos : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
      suffices h : ((m' + 2 : ℕ) : ℝ) * (eRatio S (m' + 2) z + eRatio S (m' + 2) w) ≤
          ((m' + 2 : ℕ) : ℝ) * eRatio S (m' + 2) (fun i => z i + w i) by
        exact le_of_mul_le_mul_left h hpos
      rw [mul_add, hrec_z, hrec_w, hrec_zw, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have hcard : m' + 1 ≤ (S.erase i).card := by
        rw [card_erase_of_mem hi]; omega
      have hz' : ∀ j ∈ S.erase i, 0 < z j := fun j hj => hz j (mem_of_mem_erase hj)
      have hw' : ∀ j ∈ S.erase i, 0 < w j := fun j hj => hw j (mem_of_mem_erase hj)
      have hih := ih hm1 (S.erase i) hcard z w hz' hw'
      exact harmonic_superadd (hz i hi) (hw i hi)
        (eRatio_pos (S.erase i) (m' + 1) z hcard hz')
        (eRatio_pos (S.erase i) (m' + 1) w hcard hw')
        hih

lemma esym_eq_prod_eRatio {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) (z : α → ℝ)
    (hm : m ≤ S.card) (hz : ∀ i ∈ S, 0 < z i) :
    esym S m z = ∏ r ∈ Finset.Icc 1 m, eRatio S r z := by
  induction m with
  | zero => simp [esym_zero]
  | succ m ih =>
    have hm' : m ≤ S.card := Nat.le_of_succ_le hm
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.prod_insert hnot, ← ih hm', eRatio, Nat.add_sub_cancel]
    have hne : esym S m z ≠ 0 := (esym_pos S m z hm' hz).ne'
    exact (div_mul_cancel₀ _ hne).symm

lemma esym_not_both_gt {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) (hm1 : 1 ≤ m)
    (hmS : m ≤ S.card) (z h : α → ℝ)
    (hz : ∀ i ∈ S, 0 < z i)
    (hplus : ∀ i ∈ S, 0 < z i + h i)
    (hminus : ∀ i ∈ S, 0 < z i - h i) :
    ¬ (esym S m z < esym S m (fun i => z i + h i) ∧
       esym S m z < esym S m (fun i => z i - h i)) := by
  rintro ⟨hgt1, hgt2⟩
  set a : ℕ → ℝ := fun r => eRatio S r (fun i => z i + h i)
  set b : ℕ → ℝ := fun r => eRatio S r (fun i => z i - h i)
  set c : ℕ → ℝ := fun r => eRatio S r (fun i => 2 * z i)
  have h2z : ∀ i ∈ S, 0 < 2 * z i := fun i hi => by linarith [hz i hi]
  have heq : (fun i => (z i + h i) + (z i - h i)) = fun i => 2 * z i := by
    funext i; ring
  have hle : ∀ r ∈ Finset.Icc 1 m, a r + b r ≤ c r := by
    intro r hr
    rw [mem_Icc] at hr
    have := eRatio_superadd r hr.1 S (hr.2.trans hmS) (fun i => z i + h i) (fun i => z i - h i)
      hplus hminus
    rw [heq] at this
    exact this
  have hc_pos : ∀ r ∈ Finset.Icc 1 m, 0 < c r := by
    intro r hr
    rw [mem_Icc] at hr
    exact eRatio_pos S r (fun i => 2 * z i) (hr.2.trans hmS) h2z
  have ha_pos : ∀ r ∈ Finset.Icc 1 m, 0 < a r := by
    intro r hr
    rw [mem_Icc] at hr
    exact eRatio_pos S r (fun i => z i + h i) (hr.2.trans hmS) hplus
  have hb_pos : ∀ r ∈ Finset.Icc 1 m, 0 < b r := by
    intro r hr
    rw [mem_Icc] at hr
    exact eRatio_pos S r (fun i => z i - h i) (hr.2.trans hmS) hminus
  have hprod_c : ∏ r ∈ Finset.Icc 1 m, c r = 2 ^ m * esym S m z := by
    rw [← esym_eq_prod_eRatio S m (fun i => 2 * z i) hmS h2z, esym_smul]
  have hprod_a : ∏ r ∈ Finset.Icc 1 m, a r = esym S m (fun i => z i + h i) :=
    (esym_eq_prod_eRatio S m (fun i => z i + h i) hmS hplus).symm
  have hprod_b : ∏ r ∈ Finset.Icc 1 m, b r = esym S m (fun i => z i - h i) :=
    (esym_eq_prod_eRatio S m (fun i => z i - h i) hmS hminus).symm
  have hcard : (Finset.Icc 1 m).card = m := by simp
  have hcard_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have amgm_half : ∀ (u : ℕ → ℝ), (∀ r ∈ Finset.Icc 1 m, 0 < u r) →
      (1 / 2 : ℝ) ^ m < ∏ r ∈ Finset.Icc 1 m, u r →
      (1 / 2 : ℝ) < (∑ r ∈ Finset.Icc 1 m, u r) / (m : ℝ) := by
    intro u hu hprod
    have hsum_w : ∑ _r ∈ Finset.Icc 1 m, (1 : ℝ) = (m : ℝ) := by
      simp [hcard]
    have h1 := Real.geom_mean_le_arith_mean (Finset.Icc 1 m) (fun _ => (1 : ℝ)) u
      (fun _ _ => zero_le_one) (by linarith) (fun r hr => (hu r hr).le)
    simp only [Real.rpow_one, one_mul, hsum_w] at h1
    by_contra hle_half
    push Not at hle_half
    have h2 : ((∏ r ∈ Finset.Icc 1 m, u r) ^ (m : ℝ)⁻¹) ^ m ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun r hr => (hu r hr).le) _)
        (h1.trans hle_half) m
    have h3 : ((∏ r ∈ Finset.Icc 1 m, u r) ^ (m : ℝ)⁻¹) ^ m = ∏ r ∈ Finset.Icc 1 m, u r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun r hr => (hu r hr).le)]
      rw [inv_mul_cancel₀ hcard_pos.ne', Real.rpow_one]
    linarith
  have hesym_pos_z : 0 < esym S m z := esym_pos S m z hmS hz
  have hpa : (1 / 2 : ℝ) ^ m < ∏ r ∈ Finset.Icc 1 m, (a r / c r) := by
    rw [Finset.prod_div_distrib, hprod_a, hprod_c, one_div, inv_pow,
      lt_div_iff₀ (by positivity)]
    have : (2 ^ m : ℝ)⁻¹ * (2 ^ m * esym S m z) = esym S m z := by
      field_simp
    linarith
  have hpb : (1 / 2 : ℝ) ^ m < ∏ r ∈ Finset.Icc 1 m, (b r / c r) := by
    rw [Finset.prod_div_distrib, hprod_b, hprod_c, one_div, inv_pow,
      lt_div_iff₀ (by positivity)]
    have : (2 ^ m : ℝ)⁻¹ * (2 ^ m * esym S m z) = esym S m z := by
      field_simp
    linarith
  have hsa := amgm_half (fun r => a r / c r) (fun r hr => div_pos (ha_pos r hr) (hc_pos r hr)) hpa
  have hsb := amgm_half (fun r => b r / c r) (fun r hr => div_pos (hb_pos r hr) (hc_pos r hr)) hpb
  have hsum_le : ∑ r ∈ Finset.Icc 1 m, (a r / c r + b r / c r) ≤ (m : ℝ) := by
    calc ∑ r ∈ Finset.Icc 1 m, (a r / c r + b r / c r)
        = ∑ r ∈ Finset.Icc 1 m, ((a r + b r) / c r) := by
          refine Finset.sum_congr rfl fun r _ => (add_div _ _ _).symm
      _ ≤ ∑ _r ∈ Finset.Icc 1 m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r hr => (div_le_one (hc_pos r hr)).mpr (hle r hr)
      _ = (m : ℝ) := by simp [hcard]
  rw [Finset.sum_add_distrib] at hsum_le
  have hcomb : (∑ r ∈ Finset.Icc 1 m, a r / c r) / (m : ℝ) +
      (∑ r ∈ Finset.Icc 1 m, b r / c r) / (m : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hcard_pos]
    exact hsum_le
  linarith

lemma hasDerivAt_esym {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) (z h : α → ℝ) (t : ℝ) :
    HasDerivAt (fun s => esym S (m + 1) (fun i => z i + s * h i))
      (∑ i ∈ S, h i * esym (S.erase i) m (fun j => z j + t * h j)) t := by
  unfold esym
  have hd : HasDerivAt (fun s => ∑ T ∈ S.powersetCard (m + 1), ∏ i ∈ T, (z i + s * h i))
      (∑ T ∈ S.powersetCard (m + 1),
        ∑ i ∈ T, (∏ j ∈ T.erase i, (z j + t * h j)) * h i) t := by
    refine HasDerivAt.fun_sum fun T _ => ?_
    have hprod := HasDerivAt.fun_finsetProd (u := T) (x := t)
      (f := fun i s => z i + s * h i) (f' := fun i => h i) fun i _ => by
        simpa using (hasDerivAt_id t).mul_const (h i) |>.const_add (z i)
    simpa only [smul_eq_mul] using hprod
  convert hd using 1
  have h1 : (∑ T ∈ S.powersetCard (m + 1), ∑ i ∈ T, (∏ j ∈ T.erase i, (z j + t * h j)) * h i) =
      ∑ T ∈ S.powersetCard (m + 1), ∑ i ∈ S,
        if i ∈ T then (∏ j ∈ T.erase i, (z j + t * h j)) * h i else 0 := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [mem_powersetCard] at hT
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT.1]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_filter]
  have hfilt : (S.powersetCard (m + 1)).filter (fun T => i ∈ T) =
      ((S.erase i).powersetCard m).image (insert i) := by
    ext T
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hTS, hTcard⟩, hiT⟩
      refine ⟨T.erase i, ⟨erase_subset_erase i hTS, ?_⟩, insert_erase hiT⟩
      rw [card_erase_of_mem hiT, hTcard]; rfl
    · rintro ⟨A, ⟨hAS, hAcard⟩, rfl⟩
      have hiA : i ∉ A := fun h => notMem_erase i S (hAS h)
      refine ⟨⟨insert_subset hi (hAS.trans (erase_subset i S)), ?_⟩, mem_insert_self i A⟩
      rw [card_insert_of_notMem hiA, hAcard]
  rw [hfilt, Finset.sum_image]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [mem_powersetCard] at hA
    have hiA : i ∉ A := fun h => notMem_erase i S (hA.1 h)
    rw [erase_insert hiA, mul_comm]
  · intro A hA B hB hAB
    simp only [mem_coe, mem_powersetCard] at hA hB
    have hiA : i ∉ A := fun h => notMem_erase i S (hA.1 h)
    have hiB : i ∉ B := fun h => notMem_erase i S (hB.1 h)
    have := congrArg (fun X => X.erase i) hAB
    simpa [erase_insert hiA, erase_insert hiB] using this

def mQuad {n : ℕ} (k : ℕ) (z u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    u i * v j * esym ((Finset.univ.erase i).erase j) (k - 1) z

lemma mQuad_symm {n : ℕ} (k : ℕ) (z u v : Fin n → ℝ) :
    mQuad k z u v = mQuad k z v u := by
  unfold mQuad
  have h1 : ∀ a b : Fin n → ℝ,
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        a i * b j * esym ((Finset.univ.erase i).erase j) (k - 1) z) =
      ∑ i : Fin n, ∑ j : Fin n,
        if j = i then 0 else a i * b j * esym ((Finset.univ.erase i).erase j) (k - 1) z := by
    intro a b
    refine Finset.sum_congr rfl fun i _ => ?_
    have hite : (∑ j : Fin n,
        if j = i then 0 else a i * b j * esym ((Finset.univ.erase i).erase j) (k - 1) z) =
        ∑ j : Fin n,
          if j ≠ i then a i * b j * esym ((Finset.univ.erase i).erase j) (k - 1) z else 0 := by
      refine Finset.sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]
    rw [hite, ← Finset.sum_filter]
    congr 1
    ext j; simp
  rw [h1 u v, h1 v u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, erase_right_comm]
    ring

lemma mQuad_add_left {n : ℕ} (k : ℕ) (z u₁ u₂ v : Fin n → ℝ) :
    mQuad k z (fun i => u₁ i + u₂ i) v = mQuad k z u₁ v + mQuad k z u₂ v := by
  simp only [mQuad, add_mul, Finset.sum_add_distrib]

lemma mQuad_smul_left {n : ℕ} (k : ℕ) (z : Fin n → ℝ) (c : ℝ) (u v : Fin n → ℝ) :
    mQuad k z (fun i => c * u i) v = c * mQuad k z u v := by
  simp only [mQuad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma mQuad_right_z {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (z h : Fin n → ℝ) :
    mQuad k z h z = (k : ℝ) * ∑ i : Fin n, h i * esym (Finset.univ.erase i) k z := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [mQuad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := esym_euler (Finset.univ.erase i) k' z
  calc ∑ j ∈ Finset.univ.erase i, h i * z j * esym ((Finset.univ.erase i).erase j) k' z
      = h i * ∑ j ∈ Finset.univ.erase i, z j * esym ((Finset.univ.erase i).erase j) k' z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = h i * (((k' + 1 : ℕ) : ℝ) * esym (Finset.univ.erase i) (k' + 1) z) := by rw [← he]
    _ = ((k' + 1 : ℕ) : ℝ) * (h i * esym (Finset.univ.erase i) (k' + 1) z) := by ring

lemma mQuad_z_z_pos {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) (z : Fin n → ℝ)
    (hz : ∀ i, 0 < z i) : 0 < mQuad k z z z := by
  rw [mQuad_right_z k hk z z, ← esym_euler Finset.univ k z]
  have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h3 : 0 < esym Finset.univ (k + 1) z :=
    esym_pos Finset.univ (k + 1) z (by simp; omega) (fun i _ => hz i)
  positivity

lemma mQuad_nonpos_of_orth_z {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (z h : Fin n → ℝ) (hz : ∀ i, 0 < z i) (horth : mQuad k z h z = 0) :
    mQuad k z h h ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set g : ℝ → ℝ := fun t => esym Finset.univ (k' + 2) (fun i => z i + t * h i)
  set g' : ℝ → ℝ := fun t => ∑ i : Fin n, h i * esym (Finset.univ.erase i) (k' + 1) (fun j => z j + t * h j)
  set g'' : ℝ → ℝ := fun t => mQuad (k' + 1) (fun j => z j + t * h j) h h
  have hg' : ∀ t, HasDerivAt g (g' t) t := fun t => hasDerivAt_esym Finset.univ (k' + 1) z h t
  have hg'' : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    have hd : HasDerivAt g'
        (∑ i : Fin n, h i * ∑ j ∈ Finset.univ.erase i,
          h j * esym ((Finset.univ.erase i).erase j) k' (fun m => z m + t * h m)) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      exact (hasDerivAt_esym (Finset.univ.erase i) k' z h t).const_mul (h i)
    convert hd using 1
    simp only [g'', mQuad, Nat.add_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hg'_zero : g' 0 = 0 := by
    have hmz := mQuad_right_z (k' + 1) hk z h
    rw [horth] at hmz
    have hk_ne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : ∑ i : Fin n, h i * esym (Finset.univ.erase i) (k' + 1) z = 0 :=
      (mul_eq_zero.mp hmz.symm).resolve_left hk_ne
    simpa [g'] using this
  have hg''_cont : Continuous g'' := by
    unfold g'' mQuad esym
    fun_prop
  have hg''_zero : 0 < g'' 0 := by simpa [g''] using hpos
  have h_ev1 : ∀ᶠ t in nhds (0 : ℝ), 0 < g'' t :=
    hg''_cont.continuousAt.eventually (lt_mem_nhds hg''_zero)
  have h_ev2 : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin n, 0 < z i + t * h i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun t : ℝ => z i + t * h i) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hz i))
  have h_ev := h_ev1.and h_ev2
  rw [Metric.eventually_nhds_iff] at h_ev
  rcases h_ev with ⟨δ, hδ_pos, hδ⟩
  set ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have h_in_ball : ∀ t ∈ Set.Icc (-ε) ε, dist t 0 < δ := by
    intro t ht
    rw [Real.dist_eq, sub_zero, abs_lt]
    have hε_eq : ε = δ / 2 := rfl
    constructor <;> linarith [ht.1, ht.2, hε_eq]
  have hg'_mono : StrictMonoOn g' (Set.Icc (-ε) ε) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (-ε) ε)
    · exact fun t _ => (hg'' t).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hg'' t).deriv]
      exact (hδ (h_in_ball t (interior_subset ht))).1
  have hg_mono : StrictMonoOn g (Set.Icc 0 ε) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 ε)
    · exact fun t _ => (hg' t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg' t).deriv, ← hg'_zero]
      exact hg'_mono ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1
  have hg_anti : StrictAntiOn g (Set.Icc (-ε) 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (-ε) 0)
    · exact fun t _ => (hg' t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg' t).deriv, ← hg'_zero]
      exact hg'_mono ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith, by linarith⟩ ht.2
  have hgt1 : g 0 < g ε := hg_mono ⟨le_rfl, hε_pos.le⟩ ⟨hε_pos.le, le_rfl⟩ hε_pos
  have hgt2 : g 0 < g (-ε) := hg_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hcontra := esym_not_both_gt Finset.univ (k' + 2) (by omega) (by simp; omega)
    z (fun i => ε * h i) (fun i _ => hz i)
    (fun i _ => (hδ (h_in_ball ε ⟨by linarith, le_rfl⟩)).2 i)
    (fun i _ => by
      have := (hδ (h_in_ball (-ε) ⟨le_rfl, by linarith⟩)).2 i
      linarith)
  apply hcontra
  refine ⟨?_, ?_⟩
  · simpa [g] using hgt1
  · have hsub : (fun i => z i - ε * h i) = (fun i => z i + (-ε) * h i) := by
      funext i; ring
    rw [hsub]
    simpa [g] using hgt2

lemma lorentzian_nonpos {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (z u y : Fin n → ℝ) (hz : ∀ i, 0 < z i)
    (hu : 0 < mQuad k z u u) (huy : mQuad k z y u = 0) :
    mQuad k z y y ≤ 0 := by
  set B := mQuad k z
  have hBsymm : ∀ a b, B a b = B b a := mQuad_symm k z
  have hBadd : ∀ a₁ a₂ b, B (fun i => a₁ i + a₂ i) b = B a₁ b + B a₂ b := mQuad_add_left k z
  have hBsmul : ∀ c a b, B (fun i => c * a i) b = c * B a b := mQuad_smul_left k z
  have hBsub : ∀ a₁ a₂ b, B (fun i => a₁ i - a₂ i) b = B a₁ b - B a₂ b := by
    intro a₁ a₂ b
    have h1 : (fun i => a₁ i - a₂ i) = fun i => a₁ i + (-1) * a₂ i := by funext i; ring
    rw [h1, hBadd, hBsmul]; ring
  have hBaddR : ∀ a b₁ b₂, B a (fun i => b₁ i + b₂ i) = B a b₁ + B a b₂ := by
    intro a b₁ b₂; rw [hBsymm, hBadd, hBsymm b₁, hBsymm b₂]
  have hBsmulR : ∀ c a b, B a (fun i => c * b i) = c * B a b := by
    intro c a b; rw [hBsymm, hBsmul, hBsymm]
  have hBsubR : ∀ a b₁ b₂, B a (fun i => b₁ i - b₂ i) = B a b₁ - B a b₂ := by
    intro a b₁ b₂; rw [hBsymm, hBsub, hBsymm b₁, hBsymm b₂]
  have hzz : 0 < B z z := mQuad_z_z_pos k hk hkn z hz
  set α : ℝ := B u z / B z z
  set β : ℝ := B y z / B z z
  set u' : Fin n → ℝ := fun i => u i - α * z i
  set y' : Fin n → ℝ := fun i => y i - β * z i
  have hu'z : B u' z = 0 := by
    simp only [u', hBsub, hBsmul, α]
    field_simp [hzz.ne']
    ring
  have hy'z : B y' z = 0 := by
    simp only [y', hBsub, hBsmul, β]
    field_simp [hzz.ne']
    ring
  have hquad : ∀ s : ℝ, s ^ 2 * B y' y' + 2 * s * B u' y' + B u' u' ≤ 0 := by
    intro s
    have horth : B (fun i => u' i + s * y' i) z = 0 := by
      rw [hBadd, hBsmul, hu'z, hy'z]; ring
    have hle := mQuad_nonpos_of_orth_z k hk hkn z (fun i => u' i + s * y' i) hz horth
    have hexp : B (fun i => u' i + s * y' i) (fun i => u' i + s * y' i) =
        s ^ 2 * B y' y' + 2 * s * B u' y' + B u' u' := by
      rw [hBadd, hBsmul, hBaddR, hBaddR, hBsmulR, hBsmulR, hBsymm y' u']
      ring
    linarith
  have hcs : (B u' y') ^ 2 ≤ B u' u' * B y' y' := by
    have hu'u' : B u' u' ≤ 0 := by simpa using hquad 0
    have hy'y' : B y' y' ≤ 0 := mQuad_nonpos_of_orth_z k hk hkn z y' hz hy'z
    by_cases hy0 : B y' y' = 0
    · have hlin : ∀ s : ℝ, 2 * s * B u' y' + B u' u' ≤ 0 := by
        intro s; have := hquad s; rw [hy0] at this; linarith
      have huy0 : B u' y' = 0 := by
        by_contra hne
        have := hlin ((1 - B u' u') / (2 * B u' y'))
        have hcalc : 2 * ((1 - B u' u') / (2 * B u' y')) * B u' y' = 1 - B u' u' := by
          field_simp [hne]
        linarith
      rw [hy0, huy0]; simp
    · have hy_neg : B y' y' < 0 := lt_of_le_of_ne hy'y' hy0
      have hspec := hquad (- B u' y' / B y' y')
      have hcalc : (-B u' y' / B y' y') ^ 2 * B y' y' + 2 * (-B u' y' / B y' y') * B u' y' +
          B u' u' = (B u' u' * B y' y' - (B u' y') ^ 2) / B y' y' := by
        field_simp [hy0]; ring
      rw [hcalc, div_nonpos_iff] at hspec
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith
      · linarith
  have hBu'u' : B u' u' = B u u - α ^ 2 * B z z := by
    have h1 : B u' u' = B u' u - α * B u' z := by simp only [u', hBsubR, hBsmulR]
    rw [h1, hu'z, mul_zero, sub_zero, hBsymm, show B u u' = B u u - α * B u z by
      simp only [u', hBsubR, hBsmulR]]
    have hα : α * B z z = B u z := div_mul_cancel₀ _ hzz.ne'
    rw [← hα]
    ring
  have hBy'y' : B y' y' = B y y - β ^ 2 * B z z := by
    have h1 : B y' y' = B y' y - β * B y' z := by simp only [y', hBsubR, hBsmulR]
    rw [h1, hy'z, mul_zero, sub_zero, hBsymm, show B y y' = B y y - β * B y z by
      simp only [y', hBsubR, hBsmulR]]
    have hβ : β * B z z = B y z := div_mul_cancel₀ _ hzz.ne'
    rw [← hβ]
    ring
  have hBu'y' : B u' y' = - (α * β * B z z) := by
    have h1 : B u' y' = B u' y - β * B u' z := by simp only [y', hBsubR, hBsmulR]
    rw [h1, hu'z, mul_zero, sub_zero, show B u' y = B u y - α * B z y by
      simp only [u', hBsub, hBsmul], hBsymm u y, huy, hBsymm z y]
    have hβ : β * B z z = B y z := div_mul_cancel₀ _ hzz.ne'
    rw [← hβ]
    ring
  have hu'u'_le : B u' u' ≤ 0 := mQuad_nonpos_of_orth_z k hk hkn z u' hz hu'z
  have hy'y'_le : B y' y' ≤ 0 := mQuad_nonpos_of_orth_z k hk hkn z y' hz hy'z
  have hα2_pos : 0 < α ^ 2 * B z z := by linarith
  have hstep1 : α ^ 2 * β ^ 2 * (B z z) ^ 2 ≤ (- B u' u') * (- B y' y') := by
    rw [hBu'y'] at hcs; nlinarith
  have hstep2 : (- B u' u') * (- B y' y') ≤ (α ^ 2 * B z z) * (- B y' y') := by
    nlinarith
  have hstep3 : α ^ 2 * B z z * (β ^ 2 * B z z) ≤ (α ^ 2 * B z z) * (- B y' y') := by
    nlinarith
  have hstep4 : β ^ 2 * B z z ≤ - B y' y' := le_of_mul_le_mul_left hstep3 hα2_pos
  linarith

def bernWeight {n : ℕ} (U S : Finset (Fin n)) (p : Fin n → ℝ) : ℝ :=
  ∏ m ∈ U, if m ∈ S then p m else 1 - p m

lemma bernWeight_nonneg {n : ℕ} (U S : Finset (Fin n)) (p : Fin n → ℝ)
    (hp : ∀ m ∈ U, p m ∈ Set.Icc 0 1) : 0 ≤ bernWeight U S p := by
  refine Finset.prod_nonneg fun m hm => ?_
  split_ifs
  · exact (hp m hm).1
  · linarith [(hp m hm).2]

lemma bernWeight_insert {n : ℕ} {U S : Finset (Fin n)} {i : Fin n}
    (hiU : i ∈ U) (_hiS : i ∉ S) (p : Fin n → ℝ) :
    bernWeight U (insert i S) p = p i * bernWeight (U.erase i) S p := by
  unfold bernWeight
  rw [← Finset.mul_prod_erase U _ hiU, if_pos (mem_insert_self i S)]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  have hmi : m ≠ i := ne_of_mem_erase hm
  simp [hmi]

lemma bernWeight_notMem {n : ℕ} {U S : Finset (Fin n)} {i : Fin n}
    (hiU : i ∈ U) (hiS : i ∉ S) (p : Fin n → ℝ) :
    bernWeight U S p = (1 - p i) * bernWeight (U.erase i) S p := by
  unfold bernWeight
  rw [← Finset.mul_prod_erase U _ hiU, if_neg hiS]

lemma sum_powerset_split {n : ℕ} (U : Finset (Fin n)) {i : Fin n} (hi : i ∈ U)
    (F : Finset (Fin n) → ℝ) :
    ∑ S ∈ U.powerset, F S =
      ∑ T ∈ (U.erase i).powerset, (F (insert i T) + F T) := by
  conv_lhs => rw [← insert_erase hi, powerset_insert]
  rw [Finset.sum_union]
  · rw [Finset.sum_image, Finset.sum_add_distrib, add_comm]
    intro A hA B hB hAB
    simp only [mem_coe, mem_powerset] at hA hB
    have hiA : i ∉ A := fun h => notMem_erase i U (hA h)
    have hiB : i ∉ B := fun h => notMem_erase i U (hB h)
    have := congrArg (fun X => X.erase i) hAB
    simpa [erase_insert hiA, erase_insert hiB] using this
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rw [mem_powerset] at hT1
    rw [mem_image] at hT2
    rcases hT2 with ⟨A, _, rfl⟩
    exact notMem_erase i U (hT1 (mem_insert_self i A))

lemma hasDerivAt_bernSum {n : ℕ} (U : Finset (Fin n)) (c : Finset (Fin n) → ℝ)
    (x v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ S ∈ U.powerset, c S * bernWeight U S (fun m => x m + s * v m))
      (∑ i ∈ U, v i * ∑ T ∈ (U.erase i).powerset,
        (c (insert i T) - c T) * bernWeight (U.erase i) T (fun m => x m + t * v m)) t := by
  have hd : HasDerivAt (fun s => ∑ S ∈ U.powerset, c S * bernWeight U S (fun m => x m + s * v m))
      (∑ S ∈ U.powerset, c S * ∑ i ∈ U,
        (∏ m ∈ U.erase i, if m ∈ S then x m + t * v m else 1 - (x m + t * v m)) *
          (if i ∈ S then v i else -v i)) t := by
    refine HasDerivAt.fun_sum fun S _ => ?_
    refine HasDerivAt.const_mul (c S) ?_
    have hprod := HasDerivAt.fun_finsetProd (u := U) (x := t)
      (f := fun m s => if m ∈ S then x m + s * v m else 1 - (x m + s * v m))
      (f' := fun m => if m ∈ S then v m else -v m) fun m _ => by
        split_ifs
        · simpa using (hasDerivAt_id t).mul_const (v m) |>.const_add (x m)
        · have h1 : HasDerivAt (fun s => x m + s * v m) (v m) t := by
            simpa using (hasDerivAt_id t).mul_const (v m) |>.const_add (x m)
          simpa using h1.const_sub 1
    unfold bernWeight
    simpa only [smul_eq_mul] using hprod
  convert hd using 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_powerset_split U hi]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [mem_powerset] at hT
  have hiT : i ∉ T := fun h => notMem_erase i U (hT h)
  have hprod_eq : (∏ m ∈ U.erase i, if m ∈ insert i T then x m + t * v m else 1 - (x m + t * v m)) =
      bernWeight (U.erase i) T (fun m => x m + t * v m) := by
    unfold bernWeight
    refine Finset.prod_congr rfl fun m hm => ?_
    have hmi : m ≠ i := ne_of_mem_erase hm
    simp [hmi]
  simp only [mem_insert_self, ↓reduceIte, hiT, hprod_eq]
  unfold bernWeight
  ring

def aEntry {n : ℕ} (k : ℕ) (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ T ∈ ((Finset.univ.erase i).erase j).powersetCard (k - 1),
    bernWeight ((Finset.univ.erase i).erase j) T p

lemma aEntry_eq_esym {n : ℕ} (k : ℕ) (p : Fin n → ℝ)
    (hp : ∀ m, p m ∈ Set.Ioo 0 1) {i j : Fin n} (hij : j ≠ i) :
    aEntry k p i j =
      ((∏ m : Fin n, (1 - p m)) / ((1 - p i) * (1 - p j))) *
        esym ((Finset.univ.erase i).erase j) (k - 1) (fun m => p m / (1 - p m)) := by
  unfold aEntry esym
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [mem_powersetCard] at hT
  set U := (Finset.univ.erase i).erase j
  have hprod_q : ∏ m ∈ U, (1 - p m) = (∏ m : Fin n, (1 - p m)) / ((1 - p i) * (1 - p j)) := by
    have h1 : (1 - p i) * ∏ m ∈ Finset.univ.erase i, (1 - p m) = ∏ m : Fin n, (1 - p m) :=
      Finset.mul_prod_erase Finset.univ (fun m => 1 - p m) (mem_univ i)
    have h2 : (1 - p j) * ∏ m ∈ U, (1 - p m) = ∏ m ∈ Finset.univ.erase i, (1 - p m) :=
      Finset.mul_prod_erase (Finset.univ.erase i) (fun m => 1 - p m) (mem_erase.mpr ⟨hij, mem_univ j⟩)
    have hqi : 1 - p i ≠ 0 := by linarith [(hp i).2]
    have hqj : 1 - p j ≠ 0 := by linarith [(hp j).2]
    field_simp [hqi, hqj]
    rw [← h1, ← h2]
    ring
  rw [← hprod_q]
  unfold bernWeight
  have hsplit : (∏ m ∈ U, (1 - p m)) * (∏ m ∈ T, (p m / (1 - p m))) =
      ∏ m ∈ U, ((1 - p m) * if m ∈ T then p m / (1 - p m) else 1) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hT.1]
  rw [hsplit]
  refine Finset.prod_congr rfl fun m _ => ?_
  have hqm : 1 - p m ≠ 0 := by linarith [(hp m).2]
  split_ifs
  · exact (mul_div_cancel₀ (p m) hqm).symm
  · ring

lemma aEntry_weighted_row_sum {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (p : Fin n → ℝ)
    (hsum : ∑ m : Fin n, p m = k) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, p j * (1 - p j) * aEntry k p i j =
      ∑ S : Finset (Fin n),
        (if k ≤ S.card then ((S.card : ℝ) - (k : ℝ)) else 0) * bernWeight Finset.univ S p := by
  have hterm : ∀ j ∈ Finset.univ.erase i,
      p j * (1 - p j) * aEntry k p i j =
        ∑ T ∈ (Finset.univ.erase i).powerset,
          (if k ≤ T.card then (if j ∈ T then 1 - p j else -p j) else 0) *
            bernWeight (Finset.univ.erase i) T p := by
    intro j hj
    rw [sum_powerset_split (Finset.univ.erase i) hj]
    unfold aEntry
    rw [Finset.mul_sum]
    have hfilt : (((Finset.univ.erase i).erase j).powersetCard (k - 1)) =
        (((Finset.univ.erase i).erase j).powerset).filter (fun T => T.card = k - 1) :=
      powersetCard_eq_filter
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [mem_powerset] at hT
    have hjT : j ∉ T := fun h => notMem_erase j (Finset.univ.erase i) (hT h)
    rw [bernWeight_insert hj hjT, bernWeight_notMem hj hjT, card_insert_of_notMem hjT]
    simp only [mem_insert_self, ↓reduceIte, hjT]
    by_cases h1 : T.card = k - 1
    · have hk1 : k ≤ T.card + 1 := by omega
      have hk2 : ¬ (k ≤ T.card) := by omega
      rw [if_pos h1, if_pos hk1, if_neg hk2]
      ring
    · by_cases h2 : k ≤ T.card
      · have hk1 : k ≤ T.card + 1 := by omega
        rw [if_neg h1, if_pos hk1, if_pos h2]
        ring
      · have hk1 : ¬ (k ≤ T.card + 1) := by omega
        rw [if_neg h1, if_neg hk1, if_neg h2]
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ T ∈ (Finset.univ.erase i).powerset,
      (∑ j ∈ Finset.univ.erase i,
        (if k ≤ T.card then (if j ∈ T then 1 - p j else -p j) else 0) *
          bernWeight (Finset.univ.erase i) T p) =
      (if k ≤ T.card then ((T.card : ℝ) - (k : ℝ) + p i) else 0) *
        bernWeight (Finset.univ.erase i) T p := by
    intro T hT
    rw [mem_powerset] at hT
    rw [← Finset.sum_mul]
    congr 1
    split_ifs with hcard
    · have hsum_j : ∑ j ∈ Finset.univ.erase i, (if j ∈ T then 1 - p j else -p j) =
          (∑ j ∈ Finset.univ.erase i, if j ∈ T then (1 : ℝ) else 0) -
            ∑ j ∈ Finset.univ.erase i, p j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hsum_j]
      have hcardT : (∑ j ∈ Finset.univ.erase i, if j ∈ T then (1 : ℝ) else 0) = (T.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_er : ∑ j ∈ Finset.univ.erase i, p j = (k : ℝ) - p i := by
        have := Finset.add_sum_erase Finset.univ p (mem_univ i)
        linarith
      rw [hcardT, hsum_er]
      ring
    · simp
  rw [Finset.sum_congr rfl hinner]
  have huniv : (∑ S : Finset (Fin n),
      (if k ≤ S.card then ((S.card : ℝ) - (k : ℝ)) else 0) * bernWeight Finset.univ S p) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (if k ≤ S.card then ((S.card : ℝ) - (k : ℝ)) else 0) * bernWeight Finset.univ S p := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S; simp
  rw [huniv, sum_powerset_split Finset.univ (mem_univ i)]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [mem_powerset] at hT
  have hiT : i ∉ T := fun h => notMem_erase i Finset.univ (hT h)
  rw [bernWeight_insert (mem_univ i) hiT, bernWeight_notMem (mem_univ i) hiT,
    card_insert_of_notMem hiT]
  by_cases h1 : k ≤ T.card
  · have h2 : k ≤ T.card + 1 := by omega
    simp only [h1, h2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring
  · by_cases h2 : k ≤ T.card + 1
    · have heq : T.card + 1 = k := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [show ((T.card + 1 : ℕ) : ℝ) - (k : ℝ) = 0 by
        rw [heq]; ring]
      ring
    · simp only [h1, h2, ↓reduceIte]
      ring

lemma line_convex_open {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {x y : Fin n → ℝ}
    (hx : (∀ i, x i ∈ Set.Ioo 0 1) ∧ ∑ i, x i = k)
    (hy : (∀ i, y i ∈ Set.Ioo 0 1) ∧ ∑ i, y i = k) :
    ConvexOn ℝ (Set.Icc 0 1) (fun t => truncatedExpectation k (fun i => x i + t * (y i - x i))) := by
  set v : Fin n → ℝ := fun i => y i - x i
  have hv_sum : ∑ i : Fin n, v i = 0 := by
    simp only [v, Finset.sum_sub_distrib, hx.2, hy.2, sub_self]
  set φ : ℝ → ℝ := fun t => truncatedExpectation k (fun i => x i + t * v i)
  set φ' : ℝ → ℝ := fun t => ∑ i : Fin n, v i *
    ∑ T ∈ (Finset.univ.erase i).powerset,
      (if T.card < k then (1 : ℝ) else 0) *
        bernWeight (Finset.univ.erase i) T (fun m => x m + t * v m)
  set φ'' : ℝ → ℝ := fun t => - ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    v i * v j * aEntry k (fun m => x m + t * v m) i j
  have hφ' : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have hEq : φ = fun s => ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ((min S.card k : ℕ) : ℝ) * bernWeight Finset.univ S (fun m => x m + s * v m) := by
      funext s
      unfold φ truncatedExpectation bernWeight
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp
    rw [hEq]
    have hd := hasDerivAt_bernSum Finset.univ (fun S => ((min S.card k : ℕ) : ℝ)) x v t
    convert hd using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [mem_powerset] at hT
    have hiT : i ∉ T := fun h => notMem_erase i Finset.univ (hT h)
    rw [card_insert_of_notMem hiT]
    congr 1
    by_cases hlt : T.card < k
    · have h1 : min (T.card + 1) k = T.card + 1 := min_eq_left (by omega)
      have h2 : min T.card k = T.card := min_eq_left (by omega)
      simp only [hlt, ↓reduceIte, h1, h2, Nat.cast_add, Nat.cast_one]
      ring
    · have h1 : min (T.card + 1) k = k := min_eq_right (by omega)
      have h2 : min T.card k = k := min_eq_right (by omega)
      simp only [hlt, ↓reduceIte, h1, h2, sub_self]
  have hφ'' : ∀ t, HasDerivAt φ' (φ'' t) t := by
    intro t
    have hd : HasDerivAt φ'
        (∑ i : Fin n, v i * ∑ j ∈ Finset.univ.erase i, v j *
          ∑ T ∈ ((Finset.univ.erase i).erase j).powerset,
            ((if (insert j T).card < k then (1 : ℝ) else 0) - (if T.card < k then (1 : ℝ) else 0)) *
              bernWeight ((Finset.univ.erase i).erase j) T (fun m => x m + t * v m)) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      exact (hasDerivAt_bernSum (Finset.univ.erase i) (fun T => if T.card < k then (1 : ℝ) else 0)
        x v t).const_mul (v i)
    convert hd using 1
    simp only [φ'', aEntry, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rw [powersetCard_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [mem_powerset] at hT
    have hjT : j ∉ T := fun h => notMem_erase j (Finset.univ.erase i) (hT h)
    rw [card_insert_of_notMem hjT]
    by_cases hcard : T.card = k - 1
    · have h1 : ¬ (T.card + 1 < k) := by omega
      have h2 : T.card < k := by omega
      rw [if_pos hcard, if_neg h1, if_pos h2]
      ring
    · by_cases h2 : T.card < k
      · have h1 : T.card + 1 < k := by omega
        rw [if_neg hcard, if_pos h1, if_pos h2]
        ring
      · have h1 : ¬ (T.card + 1 < k) := by omega
        rw [if_neg hcard, if_neg h1, if_neg h2]
        ring
  apply convexOn_of_deriv2_nonneg (convex_Icc 0 1)
  · exact fun t _ => (hφ' t).continuousAt.continuousWithinAt
  · exact fun t _ => (hφ' t).differentiableAt.differentiableWithinAt
  · have hderiv : deriv φ = φ' := funext fun t => (hφ' t).deriv
    rw [hderiv]
    exact fun t _ => (hφ'' t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have hderiv : deriv φ = φ' := funext fun t => (hφ' t).deriv
    change 0 ≤ deriv (deriv φ) t
    rw [hderiv, (hφ'' t).deriv]
    set p : Fin n → ℝ := fun i => x i + t * v i
    have hp_Ioo : ∀ i, p i ∈ Set.Ioo 0 1 := by
      intro i
      have hpi : p i = (1 - t) * x i + t * y i := by simp only [p, v]; ring
      rw [hpi]
      constructor
      · nlinarith [(hx.1 i).1, (hy.1 i).1, ht.1, ht.2]
      · nlinarith [(hx.1 i).2, (hy.1 i).2, ht.1, ht.2]
    have hp_sum : ∑ i : Fin n, p i = k := by
      simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero, add_zero, hx.2]
    set q : Fin n → ℝ := fun i => 1 - p i
    set z : Fin n → ℝ := fun i => p i / q i
    set C : ℝ := ∏ m : Fin n, q m
    have hq_pos : ∀ i, 0 < q i := fun i => by linarith [(hp_Ioo i).2]
    have hz_pos : ∀ i, 0 < z i := fun i => div_pos (hp_Ioo i).1 (hq_pos i)
    have hC_pos : 0 < C := Finset.prod_pos fun m _ => hq_pos m
    have hquad_rel : ∀ a b : Fin n → ℝ,
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, a i * b j * aEntry k p i j) =
          C * mQuad k z (fun i => a i / q i) (fun i => b i / q i) := by
      intro a b
      simp only [mQuad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hij : j ≠ i := ne_of_mem_erase hj
      rw [aEntry_eq_esym k p hp_Ioo hij]
      have hqi : q i ≠ 0 := (hq_pos i).ne'
      have hqj : q j ≠ 0 := (hq_pos j).ne'
      change a i * b j * (C / (q i * q j) * esym ((Finset.univ.erase i).erase j) (k - 1) z) =
        C * (a i / q i * (b j / q j) * esym ((Finset.univ.erase i).erase j) (k - 1) z)
      field_simp [hqi, hqj]
    set R : ℝ := ∑ S : Finset (Fin n),
      (if k ≤ S.card then ((S.card : ℝ) - (k : ℝ)) else 0) * bernWeight Finset.univ S p
    have hR_pos : 0 < R := by
      have hterm_nn : ∀ S : Finset (Fin n),
          0 ≤ (if k ≤ S.card then ((S.card : ℝ) - (k : ℝ)) else 0) * bernWeight Finset.univ S p := by
        intro S
        apply mul_nonneg
        · split_ifs with hs
          · have : (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hs
            linarith
          · exact le_rfl
        · exact bernWeight_nonneg Finset.univ S p fun m _ => ⟨(hp_Ioo m).1.le, (hp_Ioo m).2.le⟩
      have huniv_pos : 0 < (if k ≤ (Finset.univ : Finset (Fin n)).card
          then (((Finset.univ : Finset (Fin n)).card : ℝ) - (k : ℝ)) else 0) *
          bernWeight Finset.univ Finset.univ p := by
        rw [Finset.card_univ, Fintype.card_fin, if_pos hkn.le]
        apply mul_pos
        · have : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
          linarith
        · unfold bernWeight
          exact Finset.prod_pos fun m _ => by simp [(hp_Ioo m).1]
      exact lt_of_lt_of_le huniv_pos
        (Finset.single_le_sum (fun S _ => hterm_nn S) (mem_univ Finset.univ))
    set w : Fin n → ℝ := fun i => p i * q i
    have hu_eq : (fun i => w i / q i) = p := by
      funext i
      exact mul_div_cancel_right₀ (p i) (hq_pos i).ne'
    have hvw : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, v i * w j * aEntry k p i j = 0 := by
      calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, v i * w j * aEntry k p i j
          = ∑ i : Fin n, v i * ∑ j ∈ Finset.univ.erase i, w j * aEntry k p i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, v i * R := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [aEntry_weighted_row_sum k hk p hp_sum i]
        _ = (∑ i : Fin n, v i) * R := (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [hv_sum, zero_mul]
    have hww_pos : 0 < ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j * aEntry k p i j := by
      calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j * aEntry k p i j
          = ∑ i : Fin n, w i * ∑ j ∈ Finset.univ.erase i, w j * aEntry k p i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, w i * R := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [aEntry_weighted_row_sum k hk p hp_sum i]
        _ = (∑ i : Fin n, w i) * R := (Finset.sum_mul _ _ _).symm
        _ > 0 := by
            apply mul_pos _ hR_pos
            refine Finset.sum_pos (fun i _ => mul_pos (hp_Ioo i).1 (hq_pos i)) ?_
            exact ⟨⟨0, by omega⟩, mem_univ _⟩
    have hMyu : mQuad k z (fun i => v i / q i) p = 0 := by
      have h1 := hquad_rel v w
      rw [hu_eq, hvw] at h1
      have := h1.symm
      exact (mul_eq_zero.mp this).resolve_left hC_pos.ne'
    have hMuu : 0 < mQuad k z p p := by
      have h1 := hquad_rel w w
      rw [hu_eq] at h1
      rw [h1] at hww_pos
      exact pos_of_mul_pos_right hww_pos hC_pos.le
    have hMyy : mQuad k z (fun i => v i / q i) (fun i => v i / q i) ≤ 0 :=
      lorentzian_nonpos k hk hkn z p (fun i => v i / q i) hz_pos hMuu hMyu
    have hφ''_eq : φ'' t = - (C * mQuad k z (fun i => v i / q i) (fun i => v i / q i)) := by
      simp only [φ'']
      rw [hquad_rel v v]
    rw [hφ''_eq]
    nlinarith

lemma continuous_truncatedExpectation {n : ℕ} (k : ℕ) :
    Continuous (truncatedExpectation (n := n) k) := by
  unfold truncatedExpectation
  refine continuous_finsetSum _ fun S _ => Continuous.mul continuous_const ?_
  refine continuous_finsetProd _ fun i _ => ?_
  split_ifs
  · exact continuous_apply i
  · exact continuous_const.sub (continuous_apply i)

end OMA.P_mo_239529

theorem OMA.solution : type_of% @OMA.S_mo_239529.main := by
  intro n k hk hkn
  set P : Set (Fin n → ℝ) := {x | (∀ i, x i ∈ Set.Icc 0 1) ∧ ∑ i, x i = k}
  have hP_conv : Convex ℝ P := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · nlinarith [(hx.1 i).1, (hy.1 i).1]
      · nlinarith [(hx.1 i).2, (hy.1 i).2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2]
      nlinarith
  refine ⟨hP_conv, fun x hx y hy a b ha hb hab => ?_⟩
  rcases eq_or_lt_of_le hkn with heq | hlt
  · have hx1 : ∀ i, x i = 1 := by
      by_contra h
      push Not at h
      rcases h with ⟨i₀, hi₀⟩
      have hlti : x i₀ < 1 := lt_of_le_of_ne (hx.1 i₀).2 hi₀
      have hsum_lt : ∑ i : Fin n, x i < ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_lt_sum (fun i _ => (hx.1 i).2) ⟨i₀, Finset.mem_univ i₀, hlti⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_lt
      have hkx : ∑ i : Fin n, x i = (n : ℝ) := by rw [hx.2, heq]
      linarith
    have hy1 : ∀ i, y i = 1 := by
      by_contra h
      push Not at h
      rcases h with ⟨i₀, hi₀⟩
      have hlti : y i₀ < 1 := lt_of_le_of_ne (hy.1 i₀).2 hi₀
      have hsum_lt : ∑ i : Fin n, y i < ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_lt_sum (fun i _ => (hy.1 i).2) ⟨i₀, Finset.mem_univ i₀, hlti⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_lt
      have hky : ∑ i : Fin n, y i = (n : ℝ) := by rw [hy.2, heq]
      linarith
    have hxy : y = x := funext fun i => by rw [hx1 i, hy1 i]
    rw [hxy]
    have hax : a • x + b • x = x := by
      rw [← add_smul, hab, one_smul]
    rw [hax, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]
  · set c : Fin n → ℝ := fun _ => (k : ℝ) / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hc_Ioo : ∀ i : Fin n, c i ∈ Set.Ioo 0 1 := by
      intro i
      refine ⟨div_pos (by exact_mod_cast hk) hn_pos, (div_lt_one hn_pos).mpr ?_⟩
      exact_mod_cast hlt
    have hc_sum : ∑ i : Fin n, c i = k := by
      simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ (k : ℝ) hn_pos.ne'
    have hineq_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        truncatedExpectation k ((1 - ε) • (a • x + b • y) + ε • c) ≤
          a * truncatedExpectation k ((1 - ε) • x + ε • c) +
            b * truncatedExpectation k ((1 - ε) • y + ε • c) := by
      intro ε hε
      set xε : Fin n → ℝ := (1 - ε) • x + ε • c
      set yε : Fin n → ℝ := (1 - ε) • y + ε • c
      have hxε : (∀ i, xε i ∈ Set.Ioo 0 1) ∧ ∑ i, xε i = k := by
        refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
        · simp only [xε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [(hx.1 i).1, (hc_Ioo i).1, hε.1, hε.2]
        · simp only [xε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [(hx.1 i).2, (hc_Ioo i).2, hε.1, hε.2]
        · simp only [xε, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hx.2, hc_sum]
          ring
      have hyε : (∀ i, yε i ∈ Set.Ioo 0 1) ∧ ∑ i, yε i = k := by
        refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
        · simp only [yε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [(hy.1 i).1, (hc_Ioo i).1, hε.1, hε.2]
        · simp only [yε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [(hy.1 i).2, (hc_Ioo i).2, hε.1, hε.2]
        · simp only [yε, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hy.2, hc_sum]
          ring
      have hconv := OMA.P_mo_239529.line_convex_open hk hlt hxε hyε
      have hpt := hconv.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
        (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) ha hb hab
      dsimp only at hpt
      have hargL : (fun i => xε i + (a • (0 : ℝ) + b • (1 : ℝ)) * (yε i - xε i)) =
          (1 - ε) • (a • x + b • y) + ε • c := by
        funext i
        simp only [xε, yε, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add, mul_one]
        have : a = 1 - b := by linarith
        rw [this]
        ring
      have harg0 : (fun i => xε i + 0 * (yε i - xε i)) = xε := by funext i; ring
      have harg1 : (fun i => xε i + 1 * (yε i - xε i)) = yε := by funext i; ring
      rw [hargL, harg0, harg1] at hpt
      simpa only [smul_eq_mul] using hpt
    have hcont := OMA.P_mo_239529.continuous_truncatedExpectation (n := n) k
    have htend : ∀ u : Fin n → ℝ, Filter.Tendsto
        (fun ε : ℝ => truncatedExpectation k ((1 - ε) • u + ε • c))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (truncatedExpectation k u)) := by
      intro u
      have hlin : Continuous (fun ε : ℝ => (1 - ε) • u + ε • c) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hc0 : ContinuousAt (fun ε : ℝ => truncatedExpectation k ((1 - ε) • u + ε • c)) 0 :=
        (hcont.comp hlin).continuousAt
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    have hL := htend (a • x + b • y)
    have hR := ((htend x).const_mul a).add ((htend y).const_mul b)
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        truncatedExpectation k ((1 - ε) • (a • x + b • y) + ε • c) ≤
          a * truncatedExpectation k ((1 - ε) • x + ε • c) +
            b * truncatedExpectation k ((1 - ε) • y + ε • c) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact hineq_eps ε hε
    simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto hL hR hev
