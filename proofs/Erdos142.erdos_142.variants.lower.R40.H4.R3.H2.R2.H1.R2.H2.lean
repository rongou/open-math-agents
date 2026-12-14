import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2

namespace OMA.Erdos142R40CoverH2

open scoped Classical

private def shiftedCover (N : ℕ) (S : Finset ℕ) (δ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun x => N ≤ x + δ ∧ x + δ - N ∈ S)

private lemma isAPOfLengthFree_mono {s t : Set ℕ} {l : ℕ∞} (hst : s ⊆ t)
    (ht : t.IsAPOfLengthFree l) : s.IsAPOfLengthFree l :=
  fun u hu hap => ht u (hu.trans hst) hap

private lemma isAPOfLengthFree_empty {k : ℕ} (hk : 1 ≤ k) :
    (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht_sub ht_ap
  rw [Set.subset_empty_iff.mp ht_sub] at ht_ap
  exact absurd ht_ap (Set.not_isAPOfLength_empty (by exact_mod_cast hk))

private lemma shiftedCover_isAPOfLengthFree {N k δ : ℕ} {S : Finset ℕ} (hk : 2 ≤ k)
    (hS : (S : Set ℕ).IsAPOfLengthFree k) :
    ((shiftedCover N S δ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht_sub ht_ap
  obtain ⟨a, d, hcard, heq⟩ := ht_ap
  have hk0 : (0 : ℕ) < (k : ℕ∞) := by exact_mod_cast (by omega : 0 < k)
  have ha_mem : a ∈ t := by
    rw [heq]
    exact ⟨0, hk0, by simp⟩
  have ha_cov : a ∈ shiftedCover N S δ := ht_sub ha_mem
  have ha_lb : N ≤ a + δ := ((Finset.mem_filter.mp ha_cov).2).1
  let f : ℕ → ℕ := fun x => x + δ - N
  have ht'_sub : f '' t ⊆ (S : Set ℕ) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx_cov : x ∈ shiftedCover N S δ := ht_sub hx
    exact Finset.mem_coe.mpr ((Finset.mem_filter.mp hx_cov).2).2
  have hinj : Set.InjOn f t := by
    intro x₁ hx₁ x₂ hx₂ hfx
    have h₁ : N ≤ x₁ + δ := ((Finset.mem_filter.mp (ht_sub hx₁)).2).1
    have h₂ : N ≤ x₂ + δ := ((Finset.mem_filter.mp (ht_sub hx₂)).2).1
    dsimp only [f] at hfx
    omega
  have hcard' : ENat.card (f '' t) = (k : ℕ∞) :=
    (ENat.card_congr (Equiv.Set.imageOfInjOn f t hinj)).symm.trans hcard
  have heq' : f '' t = {(a + δ - N) + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [heq] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      refine ⟨n, hn, ?_⟩
      dsimp only [f]
      simp only [smul_eq_mul]
      omega
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a + n • d, ?_, ?_⟩
      · rw [heq]
        exact ⟨n, hn, rfl⟩
      · dsimp only [f]
        simp only [smul_eq_mul]
        omega
  exact hS (f '' t) ht'_sub ⟨a + δ - N, d, hcard', heq'⟩

private lemma shift_count_eq {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 N) :
    ((Finset.range (2 * N)).filter (fun δ => x ∈ shiftedCover N S δ)).card = S.card := by
  have hx_bounds : 1 ≤ x ∧ x ≤ N := Finset.mem_Icc.mp hx
  refine Finset.card_bij (fun δ _ => x + δ - N) ?_ ?_ ?_
  · intro δ hδ
    have hx_cov : x ∈ shiftedCover N S δ := (Finset.mem_filter.mp hδ).2
    exact ((Finset.mem_filter.mp hx_cov).2).2
  · intro δ₁ hδ₁ δ₂ hδ₂ h_eq
    have h₁ : N ≤ x + δ₁ := ((Finset.mem_filter.mp (Finset.mem_filter.mp hδ₁).2).2).1
    have h₂ : N ≤ x + δ₂ := ((Finset.mem_filter.mp (Finset.mem_filter.mp hδ₂).2).2).1
    omega
  · intro s hs
    have hs_bounds : 1 ≤ s ∧ s ≤ N := Finset.mem_Icc.mp (hS hs)
    refine ⟨N + s - x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    exact Finset.mem_filter.mpr ⟨hx, by omega, by convert hs using 1; omega⟩

private lemma exists_good_shift {N : ℕ} (hN : 0 < N) {S U : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    ∃ δ ∈ Finset.range (2 * N),
      ((U \ shiftedCover N S δ).card : ℝ) ≤
        (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) := by
  have hsum :
      ∑ δ ∈ Finset.range (2 * N), (U ∩ shiftedCover N S δ).card = U.card * S.card := by
    calc
      ∑ δ ∈ Finset.range (2 * N), (U ∩ shiftedCover N S δ).card
          = ∑ δ ∈ Finset.range (2 * N), (U.filter (fun x => x ∈ shiftedCover N S δ)).card := by
            refine Finset.sum_congr rfl fun δ _ => ?_
            rw [Finset.filter_mem_eq_inter]
      _ = ∑ δ ∈ Finset.range (2 * N),
            ∑ x ∈ U, (if x ∈ shiftedCover N S δ then 1 else 0) := by
            refine Finset.sum_congr rfl fun δ _ => ?_
            rw [Finset.card_filter]
      _ = ∑ x ∈ U, ∑ δ ∈ Finset.range (2 * N),
            (if x ∈ shiftedCover N S δ then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ U, ((Finset.range (2 * N)).filter (fun δ => x ∈ shiftedCover N S δ)).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.card_filter]
      _ = ∑ _x ∈ U, S.card := by
            refine Finset.sum_congr rfl fun x hx => ?_
            exact shift_count_eq hS (hU hx)
      _ = U.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
  have hgood : ∃ δ ∈ Finset.range (2 * N),
      U.card * S.card ≤ (2 * N) * (U ∩ shiftedCover N S δ).card := by
    by_contra! hlt
    have hne : (Finset.range (2 * N)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hstrict :
        ∑ δ ∈ Finset.range (2 * N), (2 * N) * (U ∩ shiftedCover N S δ).card <
          ∑ _δ ∈ Finset.range (2 * N), U.card * S.card :=
      Finset.sum_lt_sum_of_nonempty hne hlt
    have hlhs :
        ∑ δ ∈ Finset.range (2 * N), (2 * N) * (U ∩ shiftedCover N S δ).card =
          (2 * N) * (U.card * S.card) := by
      rw [← Finset.mul_sum, hsum]
    have hrhs :
        ∑ _δ ∈ Finset.range (2 * N), U.card * S.card = (2 * N) * (U.card * S.card) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hlhs, hrhs] at hstrict
    omega
  obtain ⟨δ, hδ, hδ_le⟩ := hgood
  refine ⟨δ, hδ, ?_⟩
  have hpart : (U \ shiftedCover N S δ).card + (U ∩ shiftedCover N S δ).card = U.card :=
    Finset.card_sdiff_add_card_inter U (shiftedCover N S δ)
  have hNpos_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpart_real :
      ((U \ shiftedCover N S δ).card : ℝ) + ((U ∩ shiftedCover N S δ).card : ℝ) =
        (U.card : ℝ) := by
    exact_mod_cast hpart
  have hδ_real : (U.card : ℝ) * (S.card : ℝ) ≤
      (2 * (N : ℝ)) * ((U ∩ shiftedCover N S δ).card : ℝ) := by
    exact_mod_cast hδ_le
  have h_div : (U.card : ℝ) * ((S.card : ℝ) / (2 * (N : ℝ))) ≤
      ((U ∩ shiftedCover N S δ).card : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  linarith

private lemma greedy_cover_steps {N : ℕ} (hN : 0 < N) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) :
    ∀ r : ℕ, ∃ ds : Fin r → ℕ,
      (((Finset.Icc 1 N).filter (fun x => ∀ i : Fin r, x ∉ shiftedCover N S (ds i))).card : ℝ) ≤
        (N : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ r := by
  have hSleN : S.card ≤ N := by
    calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
      _ = N := by simp [Nat.card_Icc]
  have hNpos_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hnonneg : 0 ≤ 1 - (S.card : ℝ) / (2 * (N : ℝ)) := by
    have hSle_real : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSleN
    have hdiv : (S.card : ℝ) / (2 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  intro r
  induction r with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [Nat.card_Icc]
  | succ r ih =>
    obtain ⟨ds, hds⟩ := ih
    let U : Finset ℕ := (Finset.Icc 1 N).filter (fun x => ∀ i : Fin r, x ∉ shiftedCover N S (ds i))
    have hU : U ⊆ Finset.Icc 1 N := Finset.filter_subset _ (Finset.Icc 1 N)
    obtain ⟨δ, _, hδ⟩ := exists_good_shift hN hS hU
    let ds' : Fin (r + 1) → ℕ := Fin.snoc ds δ
    refine ⟨ds', ?_⟩
    have hfilt :
        (Finset.Icc 1 N).filter (fun x => ∀ i : Fin (r + 1), x ∉ shiftedCover N S (ds' i)) =
          U \ shiftedCover N S δ := by
      ext x
      simp only [U, ds', Finset.mem_filter, Finset.mem_sdiff, Fin.forall_fin_succ']
      constructor
      · rintro ⟨hx, ⟨hprev, hlast⟩⟩
        exact ⟨⟨hx, fun i => by simpa [Fin.snoc_castSucc] using hprev i⟩, by simpa using hlast⟩
      · rintro ⟨⟨hx, hprev⟩, hlast⟩
        exact ⟨hx, ⟨fun i => by simpa [Fin.snoc_castSucc] using hprev i, by simpa using hlast⟩⟩
    rw [hfilt]
    calc
      ((U \ shiftedCover N S δ).card : ℝ)
          ≤ (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) := hδ
      _ ≤ ((N : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ r) *
            (1 - (S.card : ℝ) / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hds hnonneg
      _ = (N : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ (r + 1) := by
          rw [mul_assoc, ← pow_succ]

end OMA.Erdos142R40CoverH2

open OMA.Erdos142R40CoverH2 in
open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R2.H2 := by
  intro k j hk hj S hS hSne hSfree
  set N : ℕ := 4 ^ j
  have hNpos : 0 < N := by positivity
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hSleN : S.card ≤ N := by
    calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
      _ = N := by simp [Nat.card_Icc]
  set m : ℕ := (4 * j * N) / S.card + 1
  obtain ⟨ds, hds⟩ := greedy_cover_steps hNpos hS m
  let U : Finset ℕ := (Finset.Icc 1 N).filter (fun x => ∀ i : Fin m, x ∉ shiftedCover N S (ds i))
  have hNpos_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hSpos_real : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hSle_real : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSleN
  have hnonneg : 0 ≤ 1 - (S.card : ℝ) / (2 * (N : ℝ)) := by
    have hdiv : (S.card : ℝ) / (2 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hstep_exp : 1 - (S.card : ℝ) / (2 * (N : ℝ)) ≤
      Real.exp (-((S.card : ℝ) / (2 * (N : ℝ)))) := by
    have h1 := Real.add_one_le_exp (-((S.card : ℝ) / (2 * (N : ℝ))))
    linarith
  have hpow_exp : (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ m ≤
      Real.exp (-((m : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)))) := by
    calc
      (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ m
          ≤ (Real.exp (-((S.card : ℝ) / (2 * (N : ℝ))))) ^ m :=
          pow_le_pow_left₀ hnonneg hstep_exp m
      _ = Real.exp ((m : ℝ) * (-((S.card : ℝ) / (2 * (N : ℝ))))) :=
          (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-((m : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)))) := by ring_nf
  have hm_nat : 4 * j * N < m * S.card := by
    have hdiv_mod := Nat.div_add_mod (4 * j * N) S.card
    have hmod_lt : (4 * j * N) % S.card < S.card := Nat.mod_lt _ hSpos
    have hm_def : m = (4 * j * N) / S.card + 1 := rfl
    nlinarith
  have hm_real : (4 : ℝ) * (j : ℝ) * (N : ℝ) < (m : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hm_nat
  have hexp_lt : -((m : ℝ) * (S.card : ℝ) / (2 * (N : ℝ))) < -(2 * (j : ℝ)) := by
    have hdiv_gt : 2 * (j : ℝ) < (m : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have hU_lt : (U.card : ℝ) < 1 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have he2 : (4 : ℝ) < Real.exp 2 := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 2).symm
        _ = Real.exp 2 := by norm_num
    have h4j_lt : (N : ℝ) < Real.exp (2 * (j : ℝ)) := by
      have hNreal : (N : ℝ) = (4 : ℝ) ^ j := by norm_cast
      rw [hNreal]
      calc (4 : ℝ) ^ j < (Real.exp 2) ^ j := pow_lt_pow_left₀ he2 (by norm_num) (by omega)
        _ = Real.exp ((j : ℝ) * 2) := (Real.exp_nat_mul 2 j).symm
        _ = Real.exp (2 * (j : ℝ)) := by ring_nf
    calc
      (U.card : ℝ) ≤ (N : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ m := hds
      _ ≤ (N : ℝ) * Real.exp (-((m : ℝ) * (S.card : ℝ) / (2 * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left hpow_exp hNpos_real.le
      _ < (N : ℝ) * Real.exp (-(2 * (j : ℝ))) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp_lt) hNpos_real
      _ < Real.exp (2 * (j : ℝ)) * Real.exp (-(2 * (j : ℝ))) :=
          mul_lt_mul_of_pos_right h4j_lt (Real.exp_pos _)
      _ = 1 := by
          rw [← Real.exp_add]
          simp
  have hU_zero : U.card = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    linarith
  have hcov : ∀ x ∈ Finset.Icc 1 N, ∃ i : Fin m, x ∈ shiftedCover N S (ds i) := by
    intro x hx
    by_contra hnone
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx, fun i hi => hnone ⟨i, hi⟩⟩
    have hposU : 0 < U.card := Finset.card_pos.mpr ⟨x, hxU⟩
    omega
  let t : ℕ → ℕ := fun x =>
    if h : ∃ i : Fin m, x ∈ shiftedCover N S (ds i) then (Classical.choose h).val else 0
  refine ⟨t, ?_, ?_⟩
  · have himg_sub : (Finset.Icc 1 N).image t ⊆ Finset.range m := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨i, hi⟩ := hcov x hx
      have hex : ∃ i : Fin m, x ∈ shiftedCover N S (ds i) := ⟨i, hi⟩
      dsimp only [t]
      rw [dif_pos hex]
      exact Finset.mem_range.mpr (Classical.choose hex).isLt
    have himg_le : ((Finset.Icc 1 N).image t).card ≤ m := by
      calc ((Finset.Icc 1 N).image t).card ≤ (Finset.range m).card := Finset.card_le_card himg_sub
        _ = m := Finset.card_range m
    have hm_bound : m * S.card ≤ 8 * j * N := by
      have hdiv_le : ((4 * j * N) / S.card) * S.card ≤ 4 * j * N :=
        Nat.div_mul_le_self (4 * j * N) S.card
      have hm_def : m = (4 * j * N) / S.card + 1 := rfl
      nlinarith
    have hnat : ((Finset.Icc 1 N).image t).card * S.card ≤ 8 * j * N :=
      le_trans (Nat.mul_le_mul_right S.card himg_le) hm_bound
    have hNreal : (N : ℝ) = (4 : ℝ) ^ j := by norm_cast
    rw [← hNreal]
    exact_mod_cast hnat
  · intro c
    by_cases hc : c < m
    · have hsub :
          (↑((Finset.Icc 1 N).filter fun x => t x = c) : Set ℕ) ⊆
            ((shiftedCover N S (ds ⟨c, hc⟩) : Finset ℕ) : Set ℕ) := by
        intro x hx
        have hx' := Finset.mem_coe.mp hx
        have hxIcc : x ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hx').1
        have htx : t x = c := (Finset.mem_filter.mp hx').2
        have hex : ∃ i : Fin m, x ∈ shiftedCover N S (ds i) := hcov x hxIcc
        dsimp only [t] at htx
        rw [dif_pos hex] at htx
        have hch : Classical.choose hex = ⟨c, hc⟩ := Fin.ext htx
        have hspec := Classical.choose_spec hex
        rw [hch] at hspec
        exact Finset.mem_coe.mpr hspec
      exact isAPOfLengthFree_mono hsub (shiftedCover_isAPOfLengthFree (by omega) hSfree)
    · have hemp : (Finset.Icc 1 N).filter (fun x => t x = c) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxIcc : x ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hx).1
        have htx : t x = c := (Finset.mem_filter.mp hx).2
        have hex : ∃ i : Fin m, x ∈ shiftedCover N S (ds i) := hcov x hxIcc
        dsimp only [t] at htx
        rw [dif_pos hex] at htx
        have hlt : c < m := htx ▸ (Classical.choose hex).isLt
        exact hc hlt
      rw [hemp, Finset.coe_empty]
      exact isAPOfLengthFree_empty (by omega)
