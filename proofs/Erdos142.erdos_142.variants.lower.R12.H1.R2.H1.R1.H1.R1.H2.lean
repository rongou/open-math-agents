import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
Greedy covering of `[1, N]` by translates of a dense `k`-AP-free subset `A`, yielding a
`2 ^ (2 * t)`-coloring whose color classes are all `k`-AP-free for sufficiently large `t`.
-/

namespace OMA.P_Erdos142_R12_H1_R2_H1_R1_H1_R1_H2

open Filter Finset

private lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

private lemma apFree_subset {S T : Set ℕ} {k : ℕ} (hk : 1 < k) (hST : S ⊆ T)
    (hT : T.IsAPOfLengthFree k) : S.IsAPOfLengthFree k := by
  rw [apFree_iff hk] at hT ⊢
  rintro ⟨a, d, hd, hmem⟩
  exact hT ⟨a, d, hd, fun i hi => hST (hmem i hi)⟩

private def shiftSet (N : ℕ) (A : Finset ℕ) (s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun x => x + s ∈ A.image (· + N))

private lemma shiftSet_apFree {N k s : ℕ} {A : Finset ℕ} (hk : 1 < k)
    (hA : (A : Set ℕ).IsAPOfLengthFree k) :
    ((shiftSet N A s : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  rw [apFree_iff hk] at hA ⊢
  rintro ⟨a, d, hd, hmem⟩
  have h0 : a + 0 * d ∈ shiftSet N A s := hmem 0 (by omega)
  simp only [zero_mul, add_zero, shiftSet, mem_filter, mem_image] at h0
  obtain ⟨_, b0, hb0A, hb0eq⟩ := h0
  refine hA ⟨b0, d, hd, fun i hi => ?_⟩
  have hi' := hmem i hi
  simp only [Finset.mem_coe, shiftSet, Finset.mem_filter, Finset.mem_image] at hi'
  obtain ⟨_, bi, hbiA, hbieq⟩ := hi'
  have hbi : bi = b0 + i * d := by omega
  simpa [hbi] using hbiA

private lemma sum_inter_shiftSet {N : ℕ} {A U : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    ∑ s ∈ Finset.range (2 * N), (U ∩ shiftSet N A s).card = U.card * A.card := by
  have hcard : ∀ s : ℕ,
      (U ∩ shiftSet N A s).card =
        ∑ x ∈ U, if x + s ∈ A.image (· + N) then 1 else 0 := by
    intro s
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp only [mem_inter, shiftSet, mem_filter]
    constructor
    · rintro ⟨hxU, _, hxs⟩
      exact ⟨hxU, hxs⟩
    · rintro ⟨hxU, hxs⟩
      exact ⟨hxU, hU hxU, hxs⟩
  simp_rw [hcard]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ U,
      (∑ s ∈ Finset.range (2 * N), if x + s ∈ A.image (· + N) then 1 else 0) = A.card := by
    intro x hxU
    have hxI := Finset.mem_Icc.mp (hU hxU)
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt :
        (Finset.range (2 * N)).filter (fun s => x + s ∈ A.image (· + N)) =
          A.image (fun a => a + N - x) := by
      ext s
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨_, a, haA, haeq⟩
        exact ⟨a, haA, by omega⟩
      · rintro ⟨a, haA, rfl⟩
        have haI := Finset.mem_Icc.mp (hA haA)
        refine ⟨by omega, a, haA, by omega⟩
    rw [hfilt]
    refine Finset.card_image_of_injOn ?_
    intro a₁ ha₁ a₂ ha₂ heq
    dsimp only at heq
    have h1 := Finset.mem_Icc.mp (hA ha₁)
    have h2 := Finset.mem_Icc.mp (hA ha₂)
    omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

private lemma exists_good_shift {N t : ℕ} {A U : Finset ℕ} (hN : 0 < N)
    (hA : A ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) (hdens : N < A.card * 2 ^ t) :
    ∃ s ∈ Finset.range (2 * N),
      2 ^ (t + 1) * (U \ shiftSet N A s).card ≤ (2 ^ (t + 1) - 1) * U.card := by
  have hne : (Finset.range (2 * N)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hex : ∃ s ∈ Finset.range (2 * N), U.card * A.card ≤ 2 * N * (U ∩ shiftSet N A s).card := by
    by_contra! hlt
    have hsumlt :
        ∑ s ∈ Finset.range (2 * N), 2 * N * (U ∩ shiftSet N A s).card <
          ∑ _s ∈ Finset.range (2 * N), U.card * A.card :=
      Finset.sum_lt_sum_of_nonempty hne (fun s hs => hlt s hs)
    rw [← Finset.mul_sum, sum_inter_shiftSet hA hU, Finset.sum_const, Finset.card_range,
      smul_eq_mul] at hsumlt
    exact lt_irrefl _ hsumlt
  obtain ⟨s, hs, hbig⟩ := hex
  refine ⟨s, hs, ?_⟩
  have hmul : U.card * N ≤ N * (2 ^ (t + 1) * (U ∩ shiftSet N A s).card) := by
    calc U.card * N
        ≤ U.card * (A.card * 2 ^ t) := Nat.mul_le_mul_left _ (le_of_lt hdens)
      _ = (U.card * A.card) * 2 ^ t := by ring
      _ ≤ (2 * N * (U ∩ shiftSet N A s).card) * 2 ^ t := Nat.mul_le_mul_right _ hbig
      _ = N * (2 ^ (t + 1) * (U ∩ shiftSet N A s).card) := by rw [pow_succ]; ring
  have hcov : U.card ≤ 2 ^ (t + 1) * (U ∩ shiftSet N A s).card := by
    rw [mul_comm U.card N] at hmul
    exact Nat.le_of_mul_le_mul_left hmul hN
  have hsplit : (U \ shiftSet N A s).card + (U ∩ shiftSet N A s).card = U.card :=
    Finset.card_sdiff_add_card_inter U (shiftSet N A s)
  have hpow : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
  zify [hpow] at hcov hsplit ⊢
  nlinarith

private lemma greedy_cover {N t : ℕ} {A : Finset ℕ} (hN : 0 < N)
    (hA : A ⊆ Finset.Icc 1 N) (hdens : N < A.card * 2 ^ t) (m : ℕ) :
    ∃ seq : Fin m → ℕ,
      (2 ^ (t + 1)) ^ m *
          ((Finset.Icc 1 N) \ Finset.univ.biUnion (fun i : Fin m => shiftSet N A (seq i))).card ≤
        (2 ^ (t + 1) - 1) ^ m * N := by
  induction m with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    simp [Nat.card_Icc]
  | succ m ih =>
    obtain ⟨seq, hseq⟩ := ih
    let U := (Finset.Icc 1 N) \ Finset.univ.biUnion (fun i : Fin m => shiftSet N A (seq i))
    have hU : U ⊆ Finset.Icc 1 N := Finset.sdiff_subset
    obtain ⟨s, _, hs⟩ := exists_good_shift hN hA hU hdens
    let seq' : Fin (m + 1) → ℕ := Fin.snoc seq s
    refine ⟨seq', ?_⟩
    have hset :
        (Finset.Icc 1 N) \ Finset.univ.biUnion (fun i : Fin (m + 1) => shiftSet N A (seq' i)) =
          U \ shiftSet N A s := by
      apply Finset.ext
      intro x
      simp only [U, seq', Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
        not_exists]
      constructor
      · rintro ⟨hxI, hall⟩
        refine ⟨⟨hxI, fun i => ?_⟩, ?_⟩
        · simpa [Fin.snoc_castSucc] using hall i.castSucc
        · simpa [Fin.snoc_last] using hall (Fin.last m)
      · rintro ⟨⟨hxI, hprev⟩, hlast⟩
        refine ⟨hxI, fun i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · simpa [Fin.snoc_last] using hlast
        · intro j
          simpa [Fin.snoc_castSucc] using hprev j
    rw [hset]
    calc (2 ^ (t + 1)) ^ (m + 1) * (U \ shiftSet N A s).card
        = (2 ^ (t + 1)) ^ m * (2 ^ (t + 1) * (U \ shiftSet N A s).card) := by rw [pow_succ]; ring
      _ ≤ (2 ^ (t + 1)) ^ m * ((2 ^ (t + 1) - 1) * U.card) := Nat.mul_le_mul_left _ hs
      _ = (2 ^ (t + 1) - 1) * ((2 ^ (t + 1)) ^ m * U.card) := by ring
      _ ≤ (2 ^ (t + 1) - 1) * ((2 ^ (t + 1) - 1) ^ m * N) := Nat.mul_le_mul_left _ hseq
      _ = (2 ^ (t + 1) - 1) ^ (m + 1) * N := by rw [pow_succ]; ring

private lemma bernoulli_succ (a n : ℕ) :
    a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc a ^ (n + 2) + (n + 2) * a ^ (n + 1)
        ≤ a ^ (n + 2) + (n + 2) * a ^ (n + 1) + (n + 1) * a ^ n := Nat.le_add_right _ _
      _ = (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) := by ring
      _ ≤ (a + 1) * (a + 1) ^ (n + 1) := Nat.mul_le_mul_left _ ih
      _ = (a + 1) ^ (n + 2) := by ring

private lemma two_mul_pred_pow_le {M : ℕ} (hM : 2 ≤ M) : 2 * (M - 1) ^ M ≤ M ^ M := by
  obtain ⟨a, rfl⟩ : ∃ a, M = a + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h := bernoulli_succ a a
  have hle : 2 * a ^ (a + 1) ≤ a ^ (a + 1) + (a + 1) * a ^ a := by
    have heq : a ^ (a + 1) + (a + 1) * a ^ a = 2 * a ^ (a + 1) + a ^ a := by
      rw [pow_succ]; ring
    omega
  exact le_trans hle h

private lemma eventually_pow_lt_two_pow (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, 1 ≤ t ∧ t ^ C < 2 ^ (t - 1) := by
  have hlim : Tendsto (fun t : ℕ => (t : ℝ) ^ C / (2 : ℝ) ^ t) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have hlt : ∀ᶠ t : ℕ in atTop, (t : ℝ) ^ C / (2 : ℝ) ^ t < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_ge_atTop 1, hlt] with t ht1 ht
  refine ⟨ht1, ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  rw [div_lt_iff₀ h2pos] at ht
  have h2mul : (2 : ℝ) * (t : ℝ) ^ C < (2 : ℝ) ^ t := by linarith
  have h2split : (2 : ℝ) ^ t = (2 : ℝ) * (2 : ℝ) ^ (t - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel ht1]
  rw [h2split] at h2mul
  have hr : (t : ℝ) ^ C < (2 : ℝ) ^ (t - 1) := by linarith
  exact_mod_cast hr

end OMA.P_Erdos142_R12_H1_R2_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1_H1_R1.H2 := by
  intro k C hk3
  filter_upwards [OMA.P_Erdos142_R12_H1_R2_H1_R1_H1_R1_H2.eventually_pow_lt_two_pow C] with t ht
  obtain ⟨ht1, hpowlt⟩ := ht
  dsimp only
  intro A hA hdens hfree
  let N := 2 ^ (t ^ C)
  let M := 2 ^ (t + 1)
  let q := 2 ^ (t - 1)
  let L := 2 ^ (2 * t)
  have hN : 0 < N := by positivity
  have hM : 2 ≤ M := by
    change 2 ≤ 2 ^ (t + 1)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hMq : M * q = L := by
    change 2 ^ (t + 1) * 2 ^ (t - 1) = 2 ^ (2 * t)
    rw [← pow_add]
    congr 1
    omega
  obtain ⟨seq, hseq⟩ :=
    OMA.P_Erdos142_R12_H1_R2_H1_R1_H1_R1_H2.greedy_cover hN hA hdens L
  have hbern : 2 * (M - 1) ^ M ≤ M ^ M :=
    OMA.P_Erdos142_R12_H1_R2_H1_R1_H1_R1_H2.two_mul_pred_pow_le hM
  have hbern_q : 2 ^ q * (M - 1) ^ L ≤ M ^ L := by
    have hqpow := Nat.pow_le_pow_left hbern q
    rw [mul_pow, ← pow_mul, ← pow_mul, hMq] at hqpow
    exact hqpow
  have hNlt : N < 2 ^ q := Nat.pow_lt_pow_right (by decide) hpowlt
  have hpred_pos : 0 < (M - 1) ^ L := Nat.pow_pos (by omega)
  have hstrict : (M - 1) ^ L * N < M ^ L := by
    calc (M - 1) ^ L * N
        = N * (M - 1) ^ L := mul_comm _ _
      _ < 2 ^ q * (M - 1) ^ L := Nat.mul_lt_mul_of_pos_right hNlt hpred_pos
      _ ≤ M ^ L := hbern_q
  let U := (Finset.Icc 1 N) \ Finset.univ.biUnion
    (fun i : Fin L => OMA.P_Erdos142_R12_H1_R2_H1_R1_H1_R1_H2.shiftSet N A (seq i))
  have hML : M ^ L * U.card < M ^ L := lt_of_le_of_lt hseq hstrict
  have hUzero : U.card = 0 := by
    by_contra hne
    have h1 : 1 ≤ U.card := Nat.pos_of_ne_zero hne
    have hge : M ^ L ≤ M ^ L * U.card := Nat.le_mul_of_pos_right _ h1
    omega
  have hUempty : U = ∅ := Finset.card_eq_zero.mp hUzero
  have hcov : ∀ x ∈ Finset.Icc 1 N,
      ∃ i : Fin L, x ∈ OMA.P_Erdos142_R12_H1_R2_H1_R1_H1_R1_H2.shiftSet N A (seq i) := by
    intro x hx
    by_contra! hnot
    have hxU : x ∈ U := by
      refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact hnot
    rw [hUempty] at hxU
    exact Finset.notMem_empty x hxU
  classical
  have hLpos : 0 < L := by positivity
  let f : ℕ → Fin L := fun x =>
    if hx : x ∈ Finset.Icc 1 N then Classical.choose (hcov x hx) else ⟨0, hLpos⟩
  refine ⟨f, fun i => ?_⟩
  have hsub :
      ({x : ℕ | x ∈ Finset.Icc 1 N ∧ f x = i} : Set ℕ) ⊆
        ((OMA.P_Erdos142_R12_H1_R2_H1_R1_H1_R1_H2.shiftSet N A (seq i) : Finset ℕ) : Set ℕ) := by
    intro x hx
    obtain ⟨hxI, hfx⟩ := hx
    have hch := Classical.choose_spec (hcov x hxI)
    have hfeq : Classical.choose (hcov x hxI) = i := by
      rw [← hfx]
      simp only [f, dif_pos hxI]
    rw [hfeq] at hch
    exact Finset.mem_coe.mpr hch
  exact OMA.P_Erdos142_R12_H1_R2_H1_R1_H1_R1_H2.apFree_subset (by omega) hsub
    (OMA.P_Erdos142_R12_H1_R2_H1_R1_H1_R1_H2.shiftSet_apFree (by omega) hfree)
