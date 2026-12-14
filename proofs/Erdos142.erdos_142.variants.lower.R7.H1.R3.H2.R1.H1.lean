import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1

/-! Dyadic monotonicity of the extremal progression-free density. -/

open Erdos142 Finset

private lemma translate_ap {t : Set ℕ} {k : ℕ∞} (h : t.IsAPOfLength k) (N : ℕ) :
    ((fun x => N + x) '' t).IsAPOfLength k := by
  obtain ⟨a, d, hc, ht⟩ := h
  refine ⟨N + a, d, ?_, ?_⟩
  · change ((fun x => N + x) '' t).encard = k
    exact ((add_right_injective N).encard_image t).trans hc
  · rw [ht]
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (Nat.add_assoc ..)⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, (Nat.add_assoc ..).symm⟩

private lemma card_le_extremal {k N : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  swap
  · exact ⟨S, hs, hf, rfl⟩
  refine ⟨(Icc 1 N).card, ?_⟩
  rintro _ ⟨T, hT, _, rfl⟩
  exact card_le_card hT

private lemma double_bound (k N : ℕ) : r k (N * 2) ≤ r k N * 2 := by
  classical
  apply csSup_le'
  rintro _ ⟨S, hS, hf, rfl⟩
  let L := S.filter (· ≤ N)
  let U := S.filter (fun x => ¬ x ≤ N)
  let T := U.image (fun x => x - N)
  have hl : L.card ≤ r k N := by
    apply card_le_extremal
    · intro x hx
      obtain ⟨hxS, hxN⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hS hxS)).1, hxN⟩
    · exact fun t ht => hf t (ht.trans (by exact filter_subset _ _))
  have hu : T.card ≤ r k N := by
    apply card_le_extremal
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hyS, hyN⟩ := mem_filter.mp hy
      have := (mem_Icc.mp (hS hyS)).2
      exact mem_Icc.mpr (by omega)
    · intro t ht hap
      apply hf _ _ (translate_ap hap N)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := mem_image.mp (ht hx)
      obtain ⟨hyS, hyN⟩ := mem_filter.mp hy
      change N + x ∈ S
      rwa [show N + x = y by omega]
  have he : T.card = U.card := by
    apply card_image_of_injOn
    intro x hx y hy h
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    change x - N = y - N at h
    omega
  have hp : L.card + U.card = S.card := by
    exact card_filter_add_card_filter_not (· ≤ N)
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1.H1 := by
  intro k _
  apply antitone_nat_of_succ_le
  intro n
  simp only [pow_succ]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (r k (2 ^ n * 2) : ℝ) ≤ (r k (2 ^ n) : ℝ) * 2 := by
    exact_mod_cast double_bound k (2 ^ n)
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ) ^ n)]
