import OMAStatements.S_mo_249702
import Mathlib

open Set in
theorem M249702small (γ : ℝ → ℝ × ℝ) (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (h0 : γ 0 = (0, 0)) (h1 : γ 1 = (1, 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < ε ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ t - γ s = (d, 0) := by
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℕ) < n := by exact_mod_cast hnpos
    exact_mod_cast this
  have hnδ : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hδ] at hn; linarith
  set y : ℝ → ℝ := fun t => (γ t).2 with hy
  set g : ℝ → ℝ := fun s => y (s + 1 / n) - y s with hg
  have hyc : ContinuousOn y (Icc 0 1) := continuous_snd.comp_continuousOn hc
  have hgc : ContinuousOn g (Icc 0 (1 - 1 / n)) := by
    have hinv : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact hn1
    apply ContinuousOn.sub
    · refine hyc.comp (continuous_add_right _).continuousOn ?_
      intro s hs; constructor <;> simp only [mem_Icc] at hs ⊢ <;> linarith [hs.1, hs.2,
        (by positivity : (0 : ℝ) ≤ 1 / n)]
    · refine hyc.mono ?_
      intro s hs; simp only [mem_Icc] at hs ⊢; constructor <;> linarith [hs.1, hs.2,
        (by positivity : (0 : ℝ) ≤ 1 / n)]
  have hsum : ∑ k ∈ Finset.range n, g (k / n) = 0 := by
    have : ∀ k : ℕ, g (k / n) = y (((k + 1 : ℕ) : ℝ) / n) - y ((k : ℝ) / n) := by
      intro k; simp only [hg]; congr 2; push_cast; ring
    simp only [this]
    rw [Finset.sum_range_sub (fun k : ℕ => y ((k : ℝ) / n))]
    simp only [Nat.cast_zero, zero_div]
    rw [div_self hnpos.ne']
    simp [hy, h0, h1]
  have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.2 (by exact_mod_cast hnpos)⟩
  obtain ⟨k, hk, hgk⟩ := Finset.exists_le_of_sum_le hne
    (f := fun k : ℕ => g (k / n)) (g := fun _ => (0 : ℝ)) (by simp [hsum])
  obtain ⟨j, hj, hgj⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => (0 : ℝ)) (g := fun k : ℕ => g (k / n)) (by simp [hsum])
  have hmem : ∀ m ∈ Finset.range n, (m : ℝ) / n ∈ Icc (0 : ℝ) (1 - 1 / n) := by
    intro m hm
    have hm' : (m : ℝ) + 1 ≤ n := by
      have := Finset.mem_range.1 hm; exact_mod_cast this
    constructor
    · positivity
    · rw [div_le_iff₀ hnpos, sub_mul, div_mul_cancel₀ _ hnpos.ne']; linarith
  have hsub : uIcc ((k : ℝ) / n) ((j : ℝ) / n) ⊆ Icc 0 (1 - 1 / n) :=
    (ordConnected_Icc).uIcc_subset (hmem k hk) (hmem j hj)
  obtain ⟨s, hs, hgs⟩ := intermediate_value_uIcc (hgc.mono hsub)
    (show (0 : ℝ) ∈ uIcc (g (k / n)) (g (j / n)) from
      mem_uIcc.2 (Or.inl ⟨hgk, hgj⟩))
  have hs' := hsub hs
  simp only [mem_Icc] at hs'
  have hpos : (0 : ℝ) < 1 / n := by positivity
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, by linarith [hs'.2]⟩
  have htI : s + 1 / n ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hneq : γ (s + 1 / n) ≠ γ s := fun h => by
    have := hi htI hsI h; linarith
  have hyeq : (γ (s + 1 / n)).2 = (γ s).2 := by
    have : g s = 0 := hgs
    simp only [hg, hy] at this; linarith
  have hxne : (γ (s + 1 / n)).1 ≠ (γ s).1 := fun h => hneq (Prod.ext h hyeq)
  have hdist : dist (γ (s + 1 / n)) (γ s) < ε := by
    apply hU _ htI _ hsI
    rw [Real.dist_eq, show s + 1 / n - s = 1 / n by ring, abs_of_pos hpos]; exact hnδ
  have hx1 : |(γ (s + 1 / n)).1 - (γ s).1| < ε := by
    rw [Prod.dist_eq, Real.dist_eq] at hdist
    exact lt_of_le_of_lt (le_max_left _ _) hdist
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · refine ⟨(γ s).1 - (γ (s + 1 / n)).1, by linarith, ?_, s + 1 / n, htI, s, hsI, ?_⟩
    · rw [abs_sub_comm] at hx1; exact lt_of_le_of_lt (le_abs_self _) hx1
    · exact Prod.ext (by simp) (by rw [Prod.snd_sub, hyeq, sub_self])
  · refine ⟨(γ (s + 1 / n)).1 - (γ s).1, by linarith, ?_, s, hsI, s + 1 / n, htI, ?_⟩
    · exact lt_of_le_of_lt (le_abs_self _) hx1
    · exact Prod.ext (by simp) (by rw [Prod.snd_sub, hyeq, sub_self])

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_249702.main := by
  intro γ hc hi h0 h1
  simp only
  refine ⟨?_, ⟨le_of_lt one_pos, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩,
    by rw [h0, h1]; simp⟩, ?_⟩
  · set K : Set (ℝ × ℝ) := {p | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      (γ p.2 - γ p.1).2 = 0 ∧ 0 ≤ (γ p.2 - γ p.1).1} with hK
    have hF : ContinuousOn (fun p : ℝ × ℝ => γ p.2 - γ p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      apply ContinuousOn.sub
      · exact hc.comp continuous_snd.continuousOn (fun p hp => hp.2)
      · exact hc.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have hKc : IsCompact K := by
      have hcl : IsClosed ({q : ℝ × ℝ | q.2 = 0 ∧ 0 ≤ q.1}) :=
        (isClosed_eq continuous_snd continuous_const).inter (isClosed_le continuous_const continuous_fst)
      have := hF.preimage_isClosed_of_isClosed (isCompact_Icc.prod isCompact_Icc).isClosed hcl
      exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset this (fun p hp => hp.1)
    have hFK : ContinuousOn (fun p : ℝ × ℝ => (γ p.2 - γ p.1).1) K :=
      continuous_fst.comp_continuousOn (hF.mono (fun p hp => hp.1))
    convert hKc.image_of_continuousOn hFK using 1
    ext d
    constructor
    · rintro ⟨hd, s, hs, t, ht, hst⟩
      refine ⟨(s, t), ⟨⟨hs, ht⟩, ?_, ?_⟩, ?_⟩
      · simp [hst]
      · simp [hst, hd]
      · simp [hst]
    · rintro ⟨⟨s, t⟩, ⟨⟨hs, ht⟩, h2, h3⟩, rfl⟩
      exact ⟨h3, s, hs, t, ht, Prod.ext rfl h2⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨d, hd, hdε, s, hs, t, ht, hst⟩ := M249702small γ hc hi h0 h1 ε hε
    refine ⟨d, ⟨⟨hd.le, s, hs, t, ht, hst⟩, ne_of_gt hd⟩, ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hd]; exact hdε
