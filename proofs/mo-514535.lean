import OMAStatements.S_mo_514535

-- Problem: Non-coincidence of condensed/Banach Ext with Helemskii's Ext via Phillips's theorem (MathOverflow 514535)
-- Credit: @yhay81

open scoped BoundedContinuousFunction

namespace OMA.P514535

private def code (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * code s k + if s k then 1 else 2

private lemma code_strictMono (s : ℕ → Bool) : StrictMono (code s) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [code]
  split_ifs <;> omega

private lemma code_inj_prefix :
    ∀ {k j : ℕ} {s₁ s₂ : ℕ → Bool},
      code s₁ k = code s₂ j → k = j ∧ ∀ i < k, s₁ i = s₂ i
  | 0, 0, _, _, _ => ⟨rfl, fun _ hi => by omega⟩
  | 0, j + 1, s₁, s₂, h => by
    simp only [code] at h
    split_ifs at h
  | k + 1, 0, s₁, s₂, h => by
    simp only [code] at h
    split_ifs at h
  | k + 1, j + 1, s₁, s₂, h => by
    simp only [code] at h
    have hbit : s₁ k = s₂ j := by
      cases hs1 : s₁ k <;> cases hs2 : s₂ j <;> simp [hs1, hs2] at h ⊢ <;> omega
    have hprev : code s₁ k = code s₂ j := by
      cases hs1 : s₁ k <;> cases hs2 : s₂ j <;> simp [hs1, hs2] at h <;> omega
    rcases code_inj_prefix hprev with ⟨hkj, hpre⟩
    subst hkj
    refine ⟨rfl, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hpre i hlt
    · exact hbit

private lemma almostDisjoint {s₁ s₂ : ℕ → Bool} (hne : s₁ ≠ s₂) :
    (Set.range (code s₁) ∩ Set.range (code s₂)).Finite := by
  have hex : ∃ k₀ : ℕ, s₁ k₀ ≠ s₂ k₀ := by
    by_contra hall
    apply hne
    funext k
    by_contra hnk
    exact hall ⟨k, hnk⟩
  rcases hex with ⟨k₀, hk₀⟩
  refine ((Finset.range (k₀ + 1)).image (code s₁)).finite_toSet.subset ?_
  rintro n ⟨⟨k, rfl⟩, ⟨j, hj⟩⟩
  rcases code_inj_prefix hj.symm with ⟨rfl, hpre⟩
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  refine ⟨k, ?_, rfl⟩
  by_contra hge
  exact hk₀ (hpre k₀ (by omega))

private lemma not_countable_nat_bool : ¬ (Set.univ : Set (ℕ → Bool)).Countable := by
  intro hc
  have hne : (Set.univ : Set (ℕ → Bool)).Nonempty := ⟨fun _ => false, Set.mem_univ _⟩
  rcases hc.exists_eq_range hne with ⟨g, hg⟩
  let d : ℕ → Bool := fun n => !(g n n)
  have hd : d ∈ Set.range g := by
    rw [← hg]
    exact Set.mem_univ d
  rcases hd with ⟨n, hn⟩
  have hnn : g n n = d n := congrFun hn n
  simp only [d] at hnn
  cases hval : g n n <;> simp [hval] at hnn

private noncomputable def chi (s : ℕ → Bool) : ℕ →ᵇ ℝ :=
  open Classical in
  BoundedContinuousFunction.mkOfBound
    ⟨fun n => if n ∈ Set.range (code s) then 1 else 0, continuous_of_discreteTopology⟩
    1
    (fun m n => by
      dsimp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq]
      split_ifs <;> norm_num)

private lemma norm_chi_apply (s : ℕ → Bool) (n : ℕ) :
    chi s n = @ite ℝ (n ∈ Set.range (code s)) (Classical.propDecidable _) 1 0 := rfl

end OMA.P514535

open OMA.P514535 in
theorem OMA.solution : type_of% @OMA.S_mo_514535.main := by
  classical
  rintro ⟨P, hP_c0, hP_id⟩
  let Q : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) := ContinuousLinearMap.id ℝ (ℕ →ᵇ ℝ) - P
  have hQ_zero : ∀ f : ℕ →ᵇ ℝ, Filter.Tendsto f Filter.atTop (nhds 0) → Q f = 0 := by
    intro f hf
    simp [Q, hP_id f hf]
  have hcover : (Set.univ : Set (ℕ → Bool)) =
      ⋃ n : ℕ, {s : ℕ → Bool | (1 / 2 : ℝ) ≤ |Q (chi s) n|} := by
    ext s
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    have htend : Filter.Tendsto (P (chi s)) Filter.atTop (nhds 0) := hP_c0 (chi s)
    rw [Metric.tendsto_atTop] at htend
    rcases htend (1 / 2) (by norm_num) with ⟨M, hM⟩
    let n := code s M
    have hMn : M ≤ n := (code_strictMono s).id_le M
    have hPn : |P (chi s) n| < 1 / 2 := by
      simpa [Real.dist_eq] using hM n hMn
    have hchin : chi s n = 1 := by
      rw [norm_chi_apply, if_pos (Set.mem_range_self M)]
    have hQn : Q (chi s) n = 1 - P (chi s) n := by
      change (chi s - P (chi s)) n = 1 - P (chi s) n
      simp [hchin]
    refine ⟨n, ?_⟩
    rw [hQn]
    have h1 : 1 / 2 < 1 - P (chi s) n := by linarith [(abs_lt.mp hPn).2]
    linarith [le_abs_self (1 - P (chi s) n)]
  have hex_inf : ∃ n₀ : ℕ, {s : ℕ → Bool | (1 / 2 : ℝ) ≤ |Q (chi s) n₀|}.Infinite := by
    by_contra hall
    push Not at hall
    apply not_countable_nat_bool
    rw [hcover]
    exact Set.countable_iUnion fun n => (hall n).countable
  rcases hex_inf with ⟨n₀, hE_inf⟩
  let N : ℕ := ⌊2 * ‖Q‖⌋₊ + 1
  have hN_gt : 2 * ‖Q‖ < (N : ℝ) := by
    have hnn : 0 ≤ 2 * ‖Q‖ := by positivity
    simpa [N] using Nat.lt_floor_add_one (2 * ‖Q‖)
  rcases hE_inf.exists_subset_card_eq N with ⟨S, hSE, hScard⟩
  let sgn : (ℕ → Bool) → ℝ := fun s => if 0 ≤ Q (chi s) n₀ then 1 else -1
  let f : ℕ →ᵇ ℝ := ∑ s ∈ S, sgn s • chi s
  let F : Set ℕ := ⋃ s₁ ∈ S, ⋃ s₂ ∈ S.erase s₁, Set.range (code s₁) ∩ Set.range (code s₂)
  have hF_fin : F.Finite := by
    refine S.finite_toSet.biUnion fun s₁ _ => ?_
    refine (S.erase s₁).finite_toSet.biUnion fun s₂ hs₂ => ?_
    exact almostDisjoint (Finset.ne_of_mem_erase hs₂).symm
  have hfg_bound : ∀ m : ℕ, |if m ∈ F then 0 else f m| ≤ 1 := by
    intro m
    by_cases hmF : m ∈ F
    · simp [hmF]
    · rw [if_neg hmF]
      have hf_eval : f m = ∑ s ∈ S, sgn s * chi s m := by
        simp [f, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
      rw [hf_eval]
      by_cases hex : ∃ s₀ ∈ S, m ∈ Set.range (code s₀)
      · rcases hex with ⟨s₀, hs₀S, hms₀⟩
        have hsum : (∑ s ∈ S, sgn s * chi s m) = sgn s₀ := by
          rw [Finset.sum_eq_single s₀]
          · rw [norm_chi_apply, if_pos hms₀, mul_one]
          · intro s hsS hsne
            have hnot : m ∉ Set.range (code s) := by
              intro hms
              apply hmF
              simp only [F, Set.mem_iUnion, Finset.mem_erase, Set.mem_inter_iff]
              exact ⟨s₀, hs₀S, s, ⟨hsne, hsS⟩, hms₀, hms⟩
            rw [norm_chi_apply, if_neg hnot, mul_zero]
          · intro hnot; exact absurd hs₀S hnot
        rw [hsum]
        simp only [sgn]
        split_ifs <;> norm_num
      · push Not at hex
        have hsum : (∑ s ∈ S, sgn s * chi s m) = 0 := by
          refine Finset.sum_eq_zero fun s hsS => ?_
          rw [norm_chi_apply, if_neg (hex s hsS), mul_zero]
        rw [hsum]
        norm_num
  let g : ℕ →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun m => if m ∈ F then 0 else f m, continuous_of_discreteTopology⟩
      2
      (fun m n => by
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq]
        have hm := hfg_bound m
        have hn := hfg_bound n
        linarith [abs_sub (if m ∈ F then 0 else f m) (if n ∈ F then 0 else f n)])
  have hg_norm : ‖g‖ ≤ 1 := by
    rw [BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro m
    simpa [g, Real.norm_eq_abs] using hfg_bound m
  have hfg_c0 : Filter.Tendsto (f - g) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨hF_fin.toFinset.sup id + 1, fun m hm => ?_⟩
    have hmF : m ∉ F := by
      intro hmem
      have hle : m ≤ hF_fin.toFinset.sup id :=
        Finset.le_sup (f := id) (hF_fin.mem_toFinset.mpr hmem)
      omega
    have hval : (f - g) m = 0 := by
      change f m - (if m ∈ F then 0 else f m) = 0
      rw [if_neg hmF, sub_self]
    simpa [hval] using hε
  have hQ_eq : Q g = Q f := by
    have hsub : Q (f - g) = 0 := hQ_zero (f - g) hfg_c0
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub.symm
  have hlower : (N : ℝ) / 2 ≤ (Q g) n₀ := by
    rw [hQ_eq]
    have hQf : Q f = ∑ s ∈ S, sgn s • Q (chi s) := by
      simp [f, map_sum, map_smul]
    rw [hQf]
    have heval : (∑ s ∈ S, sgn s • Q (chi s)) n₀ = ∑ s ∈ S, |Q (chi s) n₀| := by
      simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply,
        BoundedContinuousFunction.coe_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    rw [heval]
    have hsum : (∑ _s ∈ S, (1 / 2 : ℝ)) ≤ ∑ s ∈ S, |Q (chi s) n₀| := by
      refine Finset.sum_le_sum fun s hsS => ?_
      exact hSE hsS
    simp only [Finset.sum_const, nsmul_eq_mul, hScard] at hsum
    linarith
  have hupper : (Q g) n₀ ≤ ‖Q‖ := by
    have h1 : |(Q g) n₀| ≤ ‖Q g‖ := by
      simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (Q g) n₀
    have h2 : ‖Q g‖ ≤ ‖Q‖ * ‖g‖ := Q.le_opNorm g
    have h3 : ‖Q‖ * ‖g‖ ≤ ‖Q‖ * 1 := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg Q)
    linarith [le_abs_self ((Q g) n₀)]
  linarith
