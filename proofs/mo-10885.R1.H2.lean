import OMAReductions.R_mo_10885_R1
import Mathlib

namespace OMA.P_mo_10885_R1_H2

open OMA.S_mo_10885 MeasureTheory Set Filter Finset
open scoped Pointwise ENNReal Topology

private def slice (n : ℕ) (s : ℝ) : Set (Edge n → ℝ) :=
  {x : Edge n → ℝ | x ∈ metricCone n ∧ ∑ e, x e < s}

private lemma scaled {n : ℕ} {r : ℝ} (hr : 0 < r) (x : Edge n → ℝ) :
    r • x ∈ metricCone n ↔ x ∈ metricCone n := by
  have val (i j : Fin n) : entry (r • x) i j = r * entry x i j := by
    unfold entry; split <;> first | rfl | split <;> simp
  change ((∀ e, 0 ≤ r * x e) ∧ ∀ i j k, _) ↔ (∀ e, 0 ≤ x e) ∧ ∀ i j k, _
  simp only [val, ← mul_add, mul_le_mul_iff_right₀ hr, mul_nonneg_iff_of_pos_left hr]

private lemma slice_scale (n : ℕ) {s : ℝ} (hs : 0 < s) :
    slice n s = s • slice n 1 := by
  ext x
  constructor
  · rintro ⟨hx, ht⟩
    refine ⟨s⁻¹ • x, ⟨(scaled (inv_pos.mpr hs) x).mpr hx, ?_⟩, smul_inv_smul₀ hs.ne' x⟩
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_lt_iff₀ hs, mul_one] using ht
  · rintro ⟨y, ⟨hy, ht⟩, rfl⟩
    refine ⟨(scaled hs y).mpr hy, ?_⟩
    change ∑ e, s * y e < s
    rw [← Finset.mul_sum]
    simpa using mul_lt_mul_of_pos_left ht hs

private lemma unit_cube_vol {n : ℕ} (a : Edge n → ℝ) :
    volume (Set.pi Set.univ (fun e : Edge n => Ico (a e) (a e + 1))) = 1 := by
  rw [volume_pi_pi]
  have h1 : ∀ e : Edge n, volume (Ico (a e) (a e + 1)) = 1 := by
    intro e
    rw [Real.volume_Ico]
    simp
  simp [h1]

private lemma volume_unitSlice_ne_top (n : ℕ) : volume (slice n 1) ≠ ⊤ := by
  have hsub : slice n 1 ⊆ Set.pi Set.univ (fun _ : Edge n => Ico (0 : ℝ) ((0 : ℝ) + 1)) := by
    intro x hx e _
    have h0 : 0 ≤ x e := hx.1.1 e
    have hle : x e ≤ ∑ e' : Edge n, x e' :=
      Finset.single_le_sum (fun e' _ => hx.1.1 e') (Finset.mem_univ e)
    exact ⟨h0, by linarith [hx.2]⟩
  have hle : volume (slice n 1) ≤ 1 := by
    calc volume (slice n 1)
        ≤ volume (Set.pi Set.univ (fun _ : Edge n => Ico (0 : ℝ) ((0 : ℝ) + 1))) :=
          measure_mono hsub
      _ = 1 := unit_cube_vol _
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

private lemma volume_slice_eq (n : ℕ) {s : ℝ} (hs : 0 < s) :
    volume (slice n s) = ENNReal.ofReal (s ^ edges n) * volume (slice n 1) := by
  rw [slice_scale n hs, Measure.addHaar_smul_of_nonneg _ hs.le]
  simp only [Module.finrank_pi, edges]

private lemma volume_slice_ne_top (n : ℕ) {s : ℝ} (hs : 0 < s) :
    volume (slice n s) ≠ ⊤ := by
  rw [volume_slice_eq n hs]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_unitSlice_ne_top n)

private lemma volume_slice_toReal (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (volume (slice n s)).toReal = s ^ edges n * (volume (slice n 1)).toReal := by
  rw [volume_slice_eq n hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs.le _)]

private noncomputable def latticeFinset (n N : ℕ) : Finset (Edge n → Fin (N + 1)) := by
  classical
  exact Finset.univ.filter (fun x : Edge n → Fin (N + 1) =>
    (∑ e, (x e : ℕ)) ≤ N ∧ triangle (fun e => (x e : ℕ)))

private lemma card_latticeFinset (n N : ℕ) :
    (latticeFinset n N).card = latticeCount n N := by
  classical
  unfold latticeFinset latticeCount
  apply congrArg Finset.card
  ext x
  simp

private lemma latticeCount_le (n N : ℕ) :
    (latticeCount n N : ℝ) ≤
      ((N : ℝ) + 2 * (edges n : ℝ) + 1) ^ edges n * (volume (slice n 1)).toReal := by
  classical
  let s : ℝ := (N : ℝ) + 2 * (edges n : ℝ) + 1
  have hs : 0 < s := by dsimp [s]; positivity
  let upCube : (Edge n → Fin (N + 1)) → Set (Edge n → ℝ) := fun z =>
    Set.pi Set.univ (fun e : Edge n => Ico (((z e : ℕ) : ℝ) + 1) ((((z e : ℕ) : ℝ) + 1) + 1))
  have hmeas : ∀ z, MeasurableSet (upCube z) :=
    fun _ => MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hvol : ∀ z, volume (upCube z) = 1 :=
    fun z => unit_cube_vol (fun e => ((z e : ℕ) : ℝ) + 1)
  have hdisj : ((latticeFinset n N : Set (Edge n → Fin (N + 1)))).PairwiseDisjoint upCube := by
    intro z₁ _ z₂ _ hne
    obtain ⟨e, he⟩ := Function.ne_iff.mp hne
    have hval_ne : (z₁ e : ℕ) ≠ (z₂ e : ℕ) := fun h => he (Fin.ext h)
    refine Set.disjoint_left.mpr (fun y hy₁ hy₂ => ?_)
    have h₁ : ((z₁ e : ℕ) : ℝ) + 1 ≤ y e ∧ y e < (((z₁ e : ℕ) : ℝ) + 1) + 1 :=
      hy₁ e (Set.mem_univ e)
    have h₂ : ((z₂ e : ℕ) : ℝ) + 1 ≤ y e ∧ y e < (((z₂ e : ℕ) : ℝ) + 1) + 1 :=
      hy₂ e (Set.mem_univ e)
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hle : ((z₁ e : ℕ) : ℝ) + 1 ≤ ((z₂ e : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith [h₁.2, h₂.1]
    · have hle : ((z₂ e : ℕ) : ℝ) + 1 ≤ ((z₁ e : ℕ) : ℝ) := by exact_mod_cast hgt
      linarith [h₂.2, h₁.1]
  have hsub : (⋃ z ∈ latticeFinset n N, upCube z) ⊆ slice n s := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨z, hz, hyz⟩
    have hz_prop : (∑ e, (z e : ℕ)) ≤ N ∧ triangle (fun e => (z e : ℕ)) := by
      unfold latticeFinset at hz
      exact (Finset.mem_filter.mp hz).2
    have hy_bd : ∀ e : Edge n, ((z e : ℕ) : ℝ) + 1 ≤ y e ∧ y e < ((z e : ℕ) : ℝ) + 2 := by
      intro e
      have h := hyz e (Set.mem_univ e)
      exact ⟨h.1, by linarith [h.2]⟩
    have hy_nn : ∀ e : Edge n, 0 ≤ y e := by
      intro e
      have h0 : (0 : ℝ) ≤ ((z e : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [(hy_bd e).1]
    have hentry_nn : ∀ a b : Fin n, 0 ≤ entry y a b := by
      intro a b
      unfold entry
      split_ifs with h1 h2
      · exact hy_nn ⟨(a, b), h1⟩
      · exact hy_nn ⟨(b, a), h2⟩
      · norm_num
    have hentry_bd : ∀ a b : Fin n, a ≠ b →
        ((entry (fun e => (z e : ℕ)) a b : ℕ) : ℝ) + 1 ≤ entry y a b ∧
        entry y a b < ((entry (fun e => (z e : ℕ)) a b : ℕ) : ℝ) + 2 := by
      intro a b hab
      unfold entry
      split_ifs with h1 h2
      · exact hy_bd ⟨(a, b), h1⟩
      · exact hy_bd ⟨(b, a), h2⟩
      · exact False.elim (hab (le_antisymm (not_lt.mp h2) (not_lt.mp h1)))
    refine ⟨⟨hy_nn, ?_⟩, ?_⟩
    · intro i j k
      by_cases hij : i = j
      · subst hij
        have hii : entry y i i = 0 := by simp [entry]
        linarith [hentry_nn i k, hentry_nn k i]
      by_cases hik : i = k
      · subst hik
        have hii : entry y i i = 0 := by simp [entry]
        linarith
      by_cases hkj : k = j
      · subst hkj
        have hkk : entry y k k = 0 := by simp [entry]
        linarith
      have h1 := hentry_bd i j hij
      have h2 := hentry_bd i k hik
      have h3 := hentry_bd k j hkj
      have htz : ((entry (fun e => (z e : ℕ)) i j : ℕ) : ℝ) ≤
          ((entry (fun e => (z e : ℕ)) i k : ℕ) : ℝ) +
            ((entry (fun e => (z e : ℕ)) k j : ℕ) : ℝ) := by
        exact_mod_cast hz_prop.2 i j k
      linarith [h1.2, h2.1, h3.1, htz]
    · have hsum_le : ∑ e : Edge n, y e ≤ ∑ e : Edge n, (((z e : ℕ) : ℝ) + 2) :=
        Finset.sum_le_sum (fun e _ => (hy_bd e).2.le)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
      have hz_sum : ∑ e : Edge n, ((z e : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hz_prop.1
      have hcard : (Fintype.card (Edge n) : ℝ) = (edges n : ℝ) := rfl
      rw [hcard] at hsum_le
      dsimp only [s]
      linarith
  have hmeas_le : ((latticeCount n N : ℕ) : ℝ≥0∞) ≤ volume (slice n s) := by
    rw [← card_latticeFinset]
    calc ((latticeFinset n N).card : ℝ≥0∞)
        = ∑ z ∈ latticeFinset n N, (1 : ℝ≥0∞) := by simp
      _ = ∑ z ∈ latticeFinset n N, volume (upCube z) :=
          Finset.sum_congr rfl (fun z _ => (hvol z).symm)
      _ = volume (⋃ z ∈ latticeFinset n N, upCube z) :=
          (measure_biUnion_finset hdisj (fun z _ => hmeas z)).symm
      _ ≤ volume (slice n s) := measure_mono hsub
  have hreal := ENNReal.toReal_mono (volume_slice_ne_top n hs) hmeas_le
  rw [ENNReal.toReal_natCast, volume_slice_toReal n hs] at hreal
  exact hreal

private lemma le_latticeCount (n N : ℕ) (hN : edges n < N) :
    ((N : ℝ) - (edges n : ℝ)) ^ edges n * (volume (slice n 1)).toReal ≤
      (latticeCount n N : ℝ) := by
  classical
  let s : ℝ := (N : ℝ) - (edges n : ℝ)
  have hs : 0 < s := by
    have hlt : (edges n : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hN
    dsimp [s]
    linarith
  let downCube : (Edge n → Fin (N + 1)) → Set (Edge n → ℝ) := fun z =>
    Set.pi Set.univ (fun e : Edge n => Ico (((z e : ℕ) : ℝ) - 1) ((((z e : ℕ) : ℝ) - 1) + 1))
  have hvol : ∀ z, volume (downCube z) = 1 :=
    fun z => unit_cube_vol (fun e => ((z e : ℕ) : ℝ) - 1)
  have hsub : slice n s ⊆ ⋃ z ∈ latticeFinset n N, downCube z := by
    intro w hw
    obtain ⟨⟨hw_nn, hw_tri⟩, hw_sum⟩ := hw
    let k : Edge n → ℕ := fun e => ⌊w e⌋₊ + 1
    have hk_gt : ∀ e : Edge n, w e < (k e : ℝ) := by
      intro e
      dsimp only [k]
      push_cast
      exact Nat.lt_floor_add_one (w e)
    have hk_le : ∀ e : Edge n, (k e : ℝ) - 1 ≤ w e := by
      intro e
      dsimp only [k]
      push_cast
      rw [add_sub_cancel_right]
      exact Nat.floor_le (hw_nn e)
    have hksum_real : ((∑ e : Edge n, k e : ℕ) : ℝ) < (N : ℝ) := by
      push_cast
      have h1 : ∑ e : Edge n, (k e : ℝ) ≤ ∑ e : Edge n, (w e + 1) :=
        Finset.sum_le_sum (fun e _ => by linarith [hk_le e])
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
      have hcard : (Fintype.card (Edge n) : ℝ) = (edges n : ℝ) := rfl
      rw [hcard] at h1
      dsimp only [s] at hw_sum
      linarith
    have hksum_lt : ∑ e : Edge n, k e < N := Nat.cast_lt.mp hksum_real
    have hke_lt : ∀ e : Edge n, k e < N + 1 := by
      intro e
      have hle : k e ≤ ∑ e' : Edge n, k e' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      omega
    let z : Edge n → Fin (N + 1) := fun e => ⟨k e, hke_lt e⟩
    have hz_mem : z ∈ latticeFinset n N := by
      unfold latticeFinset
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ z, ⟨hksum_lt.le, ?_⟩⟩
      have hentry_bd : ∀ a b : Fin n, a ≠ b →
          entry w a b < ((entry k a b : ℕ) : ℝ) ∧
          ((entry k a b : ℕ) : ℝ) - 1 ≤ entry w a b := by
        intro a b hab
        unfold entry
        split_ifs with h1 h2
        · exact ⟨hk_gt ⟨(a, b), h1⟩, hk_le ⟨(a, b), h1⟩⟩
        · exact ⟨hk_gt ⟨(b, a), h2⟩, hk_le ⟨(b, a), h2⟩⟩
        · exact False.elim (hab (le_antisymm (not_lt.mp h2) (not_lt.mp h1)))
      intro i j l
      change entry k i j ≤ entry k i l + entry k l j
      by_cases hij : i = j
      · subst hij
        simp [entry]
      by_cases hil : i = l
      · subst hil
        simp [entry]
      by_cases hlj : l = j
      · subst hlj
        simp [entry]
      have h1 := hentry_bd i j hij
      have h2 := hentry_bd i l hil
      have h3 := hentry_bd l j hlj
      have hw_ijl := hw_tri i j l
      have hreal_lt : ((entry k i j : ℕ) : ℝ) < ((entry k i l + entry k l j + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [h1.2, h2.1, h3.1, hw_ijl]
      have hnat_lt : entry k i j < entry k i l + entry k l j + 1 := Nat.cast_lt.mp hreal_lt
      omega
    refine Set.mem_iUnion₂.mpr ⟨z, hz_mem, ?_⟩
    intro e _
    change ((k e : ℝ) - 1) ≤ w e ∧ w e < ((k e : ℝ) - 1) + 1
    exact ⟨hk_le e, by linarith [hk_gt e]⟩
  have hmeas_le : volume (slice n s) ≤ ((latticeCount n N : ℕ) : ℝ≥0∞) := by
    rw [← card_latticeFinset]
    calc volume (slice n s)
        ≤ volume (⋃ z ∈ latticeFinset n N, downCube z) := measure_mono hsub
      _ ≤ ∑ z ∈ latticeFinset n N, volume (downCube z) :=
          measure_biUnion_finset_le (latticeFinset n N) downCube
      _ = ∑ _ ∈ latticeFinset n N, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl (fun z _ => hvol z)
      _ = ((latticeFinset n N).card : ℝ≥0∞) := by simp
  have hreal := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hmeas_le
  rw [ENNReal.toReal_natCast, volume_slice_toReal n hs] at hreal
  exact hreal

private theorem h2_proof : OMA.R_mo_10885_R1.H2 := by
  intro n
  let m : ℕ := edges n
  let D : ℕ := dilation n
  let V : ℝ := (volume (slice n 1)).toReal
  have hD_pos : 0 < D := Nat.factorial_pos _
  let lo : ℕ → ℝ := fun j => ((D : ℝ) - (m : ℝ) / (j : ℝ)) ^ m * V
  let hi : ℕ → ℝ := fun j => ((D : ℝ) + (2 * (m : ℝ) + 1) / (j : ℝ)) ^ m * V
  have h0a : Tendsto (fun j : ℕ => (m : ℝ) / (j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h0b : Tendsto (fun j : ℕ => (2 * (m : ℝ) + 1) / (j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo_lim : Tendsto lo atTop (𝓝 ((D : ℝ) ^ m * V)) := by
    dsimp only [lo]
    simpa using ((tendsto_const_nhds.sub h0a).pow m).mul tendsto_const_nhds
  have hhi_lim : Tendsto hi atTop (𝓝 ((D : ℝ) ^ m * V)) := by
    dsimp only [hi]
    simpa using ((tendsto_const_nhds.add h0b).pow m).mul tendsto_const_nhds
  have hlo_ev : lo ≤ᶠ[atTop] fun j : ℕ => (latticeCount n (j * D) : ℝ) / (j : ℝ) ^ m := by
    filter_upwards [eventually_ge_atTop (m + 1)] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have : 0 < j := by omega
      exact Nat.cast_pos.mpr this
    have hjm_pos : (0 : ℝ) < (j : ℝ) ^ m := pow_pos hj_pos m
    have hm_lt : edges n < j * D := by
      change m < j * D
      calc m < j := by omega
        _ = j * 1 := (Nat.mul_one j).symm
        _ ≤ j * D := Nat.mul_le_mul_left j hD_pos
    have hbd := div_le_div_of_nonneg_right (le_latticeCount n (j * D) hm_lt) hjm_pos.le
    have hrew : (((j * D : ℕ) : ℝ) - (m : ℝ)) ^ m * V / (j : ℝ) ^ m = lo j := by
      dsimp only [lo]
      rw [mul_div_right_comm, ← div_pow]
      congr 2
      push_cast
      field_simp [hj_pos.ne']
    rwa [hrew] at hbd
  have hhi_ev : (fun j : ℕ => (latticeCount n (j * D) : ℝ) / (j : ℝ) ^ m) ≤ᶠ[atTop] hi := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hjm_pos : (0 : ℝ) < (j : ℝ) ^ m := pow_pos hj_pos m
    have hbd := div_le_div_of_nonneg_right (latticeCount_le n (j * D)) hjm_pos.le
    have hrew : (((j * D : ℕ) : ℝ) + 2 * (m : ℝ) + 1) ^ m * V / (j : ℝ) ^ m = hi j := by
      dsimp only [hi]
      rw [mul_div_right_comm, ← div_pow]
      congr 2
      push_cast
      field_simp [hj_pos.ne']
      ring
    rwa [hrew] at hbd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim hlo_ev hhi_ev

end OMA.P_mo_10885_R1_H2

theorem OMA.solution : OMA.R_mo_10885_R1.H2 :=
  OMA.P_mo_10885_R1_H2.h2_proof
