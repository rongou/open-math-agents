import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R50.H2.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R50.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R50_H2_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): basic facts about `Erdos142.r` (max AP-free subset of `[1, N]`). -/

private lemma od_free_empty (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
  intro t ht hap
  have h0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
  subst h0
  obtain ⟨a, d, hc, -⟩ := hap
  rw [← hc]
  change Set.encard (∅ : Set ℕ) ≤ 1
  simp

private lemma od_free_mono {s t : Set ℕ} {l : ℕ∞} (h : t ⊆ s) (hs : s.IsAPOfLengthFree l) :
    t.IsAPOfLengthFree l :=
  fun u hu hap => hs u (hu.trans h) hap

private lemma od_ap_shift {t : Set ℕ} {l : ℕ∞} (c : ℕ) (h : t.IsAPOfLength l) :
    ((· + c) '' t).IsAPOfLength l := by
  obtain ⟨a, d, hcard, heq⟩ := h
  refine ⟨a + c, d, ?_, ?_⟩
  · rw [← hcard]
    first
    | exact (add_left_injective c).encard_image t
    | exact Function.Injective.encard_image (add_left_injective c) t
    | (change Set.encard _ = Set.encard _; exact (add_left_injective c).encard_image t)
  · rw [heq]
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by simp only [smul_eq_mul]; ring⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, by simp only [smul_eq_mul]; ring⟩

private lemma od_r_le {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) : S.card ≤ Erdos142.r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

private lemma od_free_shift {S : Set ℕ} {l : ℕ∞} (c : ℕ) (hS : S.IsAPOfLengthFree l) :
    ((· + c) '' S).IsAPOfLengthFree l := by
  intro u hu hap
  by_contra hl
  rw [not_le] at hl
  obtain ⟨a, d, hcard, heq⟩ := hap
  have hau : a ∈ u := by
    rw [heq]
    exact ⟨0, lt_trans (by norm_num : ((0 : ℕ) : ℕ∞) < 1) hl, by simp⟩
  have hge : ∀ x ∈ u, c ≤ x := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := hu hx
    show c ≤ y + c
    omega
  have hac := hge a hau
  have hinj : Set.InjOn (· - c) u := by
    intro x hx y hy hxy
    have := hge x hx
    have := hge y hy
    simp only at hxy
    omega
  refine absurd (hS ((· - c) '' u) ?_ ⟨a - c, d, ?_, ?_⟩) (not_le.mpr hl)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hu hx
    show y + c - c ∈ S
    rwa [Nat.add_sub_cancel]
  · rw [← hcard]
    first
    | exact hinj.encard_image
    | exact Set.InjOn.encard_image hinj
  · rw [heq]
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      refine ⟨n, hn, ?_⟩
      simp only [smul_eq_mul]
      generalize n * d = m
      omega
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a + n • d, ⟨n, hn, rfl⟩, ?_⟩
      simp only [smul_eq_mul]
      generalize n * d = m
      omega

private lemma od_r_mem (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞) ∧ S.card = Erdos142.r k N := by
  have hne : Set.Nonempty {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} := ⟨0, ∅, Finset.empty_subset _, od_free_empty k, rfl⟩
  have hb : BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞))} := by
    refine ⟨N, ?_⟩
    rintro x ⟨T, hT, -, rfl⟩
    simpa using Finset.card_le_card hT
  obtain ⟨S, hS, hf, h⟩ := Nat.sSup_mem hne hb
  exact ⟨S, hS, hf, h⟩

private lemma od_free_of_shift {A : Set ℕ} {l : ℕ∞} (c : ℕ) (h : ((· + c) '' A).IsAPOfLengthFree l) :
    A.IsAPOfLengthFree l :=
  fun u hu hap => h _ (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hu hx, rfl⟩) (od_ap_shift c hap)

private lemma od_cover_avg (N : ℕ) (A U : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    ∑ t ∈ Finset.range (2 * N), (U.filter (fun x => ∃ y ∈ A, x + N = y + t)).card = U.card * A.card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones U, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [one_mul, ← Finset.card_filter]
  have hx' := Finset.mem_Icc.mp (hU hx)
  rw [show (Finset.range (2 * N)).filter (fun t => ∃ y ∈ A, x + N = y + t) =
      A.image (fun y => x + N - y) by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, y, hy, h⟩
      exact ⟨y, hy, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      have := Finset.mem_Icc.mp (hA hy)
      exact ⟨by omega, y, hy, by omega⟩]
  rw [Finset.card_image_of_injOn]
  intro a ha b hb h
  have := Finset.mem_Icc.mp (hA ha)
  have := Finset.mem_Icc.mp (hA hb)
  simp only at h
  omega

private lemma od_cover (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hne : A.Nonempty) :
    ∃ T : Finset ℕ, (T.card : ℝ) * A.card ≤ 4 * N * Real.log N ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ t ∈ T, ∃ y ∈ A, x + N = y + t := by
  classical
  have ha1 : 1 ≤ A.card := Finset.card_pos.mpr hne
  have haN : A.card ≤ N := by simpa using Finset.card_le_card hA
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hapos : (0 : ℝ) < A.card := by exact_mod_cast ha1
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (A.card : ℝ) / (2 * N) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by
    rw [hx]
    have : (A.card : ℝ) ≤ N := by exact_mod_cast haN
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨Unc, hUnc⟩ : ∃ Unc : Finset ℕ → Finset ℕ,
      Unc = fun T => (Finset.Icc 1 N).filter (fun z => ∀ t ∈ T, ¬ ∃ y ∈ A, z + N = y + t) := ⟨_, rfl⟩
  have greedy : ∀ m : ℕ, ∃ T : Finset ℕ, T.card ≤ m ∧ ((Unc T).card : ℝ) ≤ N * (1 - x) ^ m := by
    intro m
    induction m with
    | zero => exact ⟨∅, by simp, by simp [hUnc]⟩
    | succ m ih =>
      obtain ⟨T, hT, hU⟩ := ih
      have hUsub : Unc T ⊆ Finset.Icc 1 N := by rw [hUnc]; exact Finset.filter_subset _ _
      have havg := od_cover_avg N A (Unc T) hA hUsub
      obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (Finset.range (2 * N))
        (fun t => ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card)
        ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hbig : (Unc T).card * A.card ≤ 2 * N * ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card := by
        rw [← havg]
        calc _ ≤ ∑ t' ∈ Finset.range (2 * N), ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card :=
              Finset.sum_le_sum hmax
          _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      refine ⟨insert t T, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
      have hU' : Unc (insert t T) = (Unc T).filter (fun z => ¬ ∃ y ∈ A, z + N = y + t) := by
        rw [hUnc]
        simp only [Finset.filter_filter]
        apply Finset.filter_congr
        intro z _
        simp only [Finset.mem_insert, forall_eq_or_imp]
        tauto
      rw [hU']
      have hsplit : ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card +
          ((Unc T).filter (fun z => ¬ ∃ y ∈ A, z + N = y + t)).card = (Unc T).card := by
        first
        | exact Finset.card_filter_add_card_filter_not (s := Unc T) _
        | exact Finset.filter_card_add_filter_neg_card_eq_card _
      have h1 : (((Unc T).filter (fun z => ¬ ∃ y ∈ A, z + N = y + t)).card : ℝ) =
          (Unc T).card - ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card := by
        have := congrArg (Nat.cast (R := ℝ)) hsplit
        push_cast at this
        linarith
      have h2 : ((Unc T).card : ℝ) * A.card ≤
          2 * N * ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card := by exact_mod_cast hbig
      have h3 : ((Unc T).card : ℝ) * x ≤ ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card := by
        have e : ((Unc T).card : ℝ) * x = ((Unc T).card * A.card) / (2 * N) := by rw [hx]; ring
        rw [e]
        first
        | (rw [div_le_iff₀ (by positivity)]; linarith)
        | (rw [div_le_iff (by positivity)]; linarith)
      rw [h1, pow_succ]
      calc ((Unc T).card : ℝ) - ((Unc T).filter (fun z => ∃ y ∈ A, z + N = y + t)).card
          ≤ (Unc T).card - (Unc T).card * x := by linarith
        _ = (Unc T).card * (1 - x) := by ring
        _ ≤ N * (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right hU (by linarith)
        _ = N * ((1 - x) ^ m * (1 - x)) := by ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊2 * N * Real.log N / A.card⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨T, hT, hU⟩ := greedy m
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log N := by
    have h1 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    linarith
  have hlogpos : 0 ≤ 2 * N * Real.log N / A.card := by positivity
  have hmgt : 2 * N * Real.log N / A.card < m := by
    rw [hm]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmle : (m : ℝ) ≤ 2 * N * Real.log N / A.card + 1 := by
    rw [hm]
    push_cast
    have := Nat.floor_le hlogpos
    linarith
  have hzero : (Unc T).card = 0 := by
    have hxm : Real.log N < x * m := by
      have h1 : 2 * N * Real.log N < m * A.card := by
        first
        | exact (div_lt_iff₀ hapos).mp hmgt
        | exact (div_lt_iff hapos).mp hmgt
      have e : x * m = (m * A.card) / (2 * N) := by rw [hx]; ring
      rw [e]
      first
      | (rw [lt_div_iff₀ (by positivity)]; linarith)
      | (rw [lt_div_iff (by positivity)]; linarith)
    have hlt : ((Unc T).card : ℝ) < 1 := by
      calc ((Unc T).card : ℝ) ≤ N * (1 - x) ^ m := hU
        _ ≤ N * Real.exp (-x * m) := by
          apply mul_le_mul_of_nonneg_left _ hNpos.le
          have hb : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
          calc (1 - x) ^ m ≤ (Real.exp (-x)) ^ m := by
                first
                | exact pow_le_pow_left (by linarith) hb m
                | exact pow_le_pow_left₀ (by linarith) hb m
            _ = Real.exp (-x * m) := by rw [← Real.exp_nat_mul]; ring_nf
        _ < N * Real.exp (-Real.log N) := by
          apply mul_lt_mul_of_pos_left _ hNpos
          apply Real.exp_lt_exp.mpr
          linarith
        _ = 1 := by
          rw [Real.exp_neg, Real.exp_log hNpos]
          field_simp
    have : (Unc T).card < 1 := by exact_mod_cast hlt
    omega
  refine ⟨T, ?_, ?_⟩
  · have hTc : (T.card : ℝ) ≤ 2 * N * Real.log N / A.card + 1 := by
      have : (T.card : ℝ) ≤ m := by exact_mod_cast hT
      linarith
    have haN' : (A.card : ℝ) ≤ N := by exact_mod_cast haN
    have e : (2 * N * Real.log N / A.card + 1) * A.card = 2 * N * Real.log N + A.card := by
      field_simp
    calc (T.card : ℝ) * A.card ≤ (2 * N * Real.log N / A.card + 1) * A.card :=
          mul_le_mul_of_nonneg_right hTc hapos.le
      _ = 2 * N * Real.log N + A.card := e
      _ ≤ 4 * N * Real.log N := by nlinarith [mul_le_mul_of_nonneg_left hlog2 hNpos.le]
  · intro z hz
    by_contra hcon
    have hmem : z ∈ Unc T := by
      rw [hUnc]
      exact Finset.mem_filter.mpr ⟨hz, fun t ht h => hcon ⟨t, ht, h⟩⟩
    rw [Finset.card_eq_zero.mp hzero] at hmem
    simp at hmem

private lemma od_free_single (k : ℕ) (hk : 2 ≤ k) (z : ℕ) :
    (({z} : Finset ℕ) : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
  intro t ht hap
  obtain ⟨a, d, hc, -⟩ := hap
  exfalso
  have hts : t ⊆ ({z} : Set ℕ) := by simpa using ht
  have h1 : t.encard ≤ 1 := by
    calc t.encard ≤ ({z} : Set ℕ).encard := by
          first
          | exact Set.encard_le_card hts
          | exact Set.encard_le_encard hts
          | exact Set.encard_mono hts
      _ = 1 := Set.encard_singleton z
  have h2 : (k : ℕ∞) ≤ 1 := by rw [← hc]; exact h1
  have : k ≤ 1 := by exact_mod_cast h2
  omega

private lemma od_r_pos (k N : ℕ) (hk : 2 ≤ k) (hN : 1 ≤ N) : 1 ≤ Erdos142.r k N := by
  have := od_r_le (k := k) (N := N) (S := {1}) (by intro x hx; rw [Finset.mem_singleton] at hx; subst hx; rw [Finset.mem_Icc]; omega)
    (od_free_single k hk 1)
  simpa using this

private lemma od_color (k N : ℕ) (hk : 2 ≤ k) (hN : 2 ≤ N) :
    ∃ q : ℕ, ∃ c : ℕ → Fin q, (q : ℝ) * (Erdos142.r k N : ℝ) ≤ 4 * N * Real.log N ∧
      ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = j}.IsAPOfLengthFree (k : ℕ∞) := by
  classical
  obtain ⟨S, hS, hf, hc⟩ := od_r_mem k N
  have hne : S.Nonempty := by
    rw [← Finset.card_pos, hc]
    exact od_r_pos k N hk (by omega)
  obtain ⟨T, hTc, hcov⟩ := od_cover N hN S hS hne
  have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨t0, ht0, -⟩ := hcov 1 h1
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, g = fun x =>
      if h : x ∈ Finset.Icc 1 N then Classical.choose (hcov x h) else t0 := ⟨_, rfl⟩
  have hgT : ∀ x, g x ∈ T := by
    intro x
    rw [hg]
    simp only
    split_ifs with h
    · exact (Classical.choose_spec (hcov x h)).1
    · exact ht0
  have hgcov : ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ S, x + N = y + g x := by
    intro x hx
    rw [hg]
    simp only [dif_pos hx]
    exact (Classical.choose_spec (hcov x hx)).2
  refine ⟨T.card, fun x => T.equivFin ⟨g x, hgT x⟩, ?_, ?_⟩
  · rw [← hc]
    exact hTc
  · intro j
    apply od_free_of_shift N
    refine od_free_mono ?_ (od_free_shift ((T.equivFin.symm j : ℕ)) hf)
    rintro _ ⟨x, ⟨hxI, hxj⟩, rfl⟩
    have hxI' : x ∈ Finset.Icc 1 N := by
      rw [Finset.mem_Icc]
      exact hxI
    obtain ⟨y, hy, hxy⟩ := hgcov x hxI'
    have hgj : g x = (T.equivFin.symm j : ℕ) := by
      rw [← hxj]
      simp
    refine ⟨y, Finset.mem_coe.mpr hy, ?_⟩
    show y + (T.equivFin.symm j : ℕ) = x + N
    rw [← hgj]
    omega

private lemma od_ap_set (a d k : ℕ) (hd : 0 < d) :
    ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} : Set ℕ).IsAPOfLength (k : ℕ∞) := by
  refine ⟨a, d, ?_, rfl⟩
  have e : ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} : Set ℕ) =
      (((Finset.range k).image (fun n => a + n * d) : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      smul_eq_mul, Nat.cast_lt, exists_prop]
  change Set.encard _ = _
  rw [e, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _
    (fun x y h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)), Finset.card_range]

private lemma od_no_mono {q k N : ℕ} (c : ℕ → Fin q)
    (hfree : ∀ j : Fin q, {x : ℕ | x ∈ Set.Icc 1 N ∧ c x = j}.IsAPOfLengthFree (k : ℕ∞)) (hk : 2 ≤ k)
    (a d : ℕ) (ha : 1 ≤ a) (hd : 0 < d) (hle : a + (k - 1) * d ≤ N)
    (hmono : ∀ i < k, c (a + i * d) = c a) : False := by
  have h := hfree (c a) _ ?_ (od_ap_set a d k hd)
  · have : k ≤ 1 := by exact_mod_cast h
    omega
  · rintro _ ⟨n, hn, rfl⟩
    have hn' : n < k := by exact_mod_cast hn
    have hnd : n * d ≤ (k - 1) * d := Nat.mul_le_mul_right _ (by omega)
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · show a + n • d ≤ N
      rw [smul_eq_mul]
      omega
    · show c (a + n • d) = c a
      rw [smul_eq_mul]
      exact hmono n hn'

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3.H1
  intro k hk
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  obtain ⟨q, c, hq, hfree⟩ := od_color k N (by omega) hN
  refine ⟨q, hq, c, ?_⟩
  intro a d ha hd hle hmono
  exact od_no_mono c hfree (by omega) a d ha hd hle hmono

end ODStep_Erdos142_erdos_142_variants_lower_R50_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3.H1 := ODStep_Erdos142_erdos_142_variants_lower_R50_H2_R3_H1.leaf
