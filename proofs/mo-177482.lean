import OMAStatements.S_mo_177482

namespace OMA.X_mo_177482

def stages (n : ℕ) : Subgroup ℂˣ := rootsOfUnity (2 ^ n) ℂ

lemma stages_mono : Monotone stages :=
  fun _ _ h => rootsOfUnity_le_of_dvd (pow_dvd_pow 2 h)

def prufer : Subgroup ℂˣ := ⨆ n, stages n

lemma stage_le (n : ℕ) : stages n ≤ prufer := le_iSup stages n

lemma order_power (x : prufer) : ∃ n : ℕ, orderOf (x : ℂˣ) = 2 ^ n := by
  obtain ⟨n, hn⟩ := (Subgroup.mem_iSup_of_directed stages_mono.directed_le).mp x.property
  exact ((Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one ((mem_rootsOfUnity _ _).mp hn))).imp fun _ h => h.2

lemma mem_powers_of_dvd {x y : ℂˣ}
    (h : orderOf x ∣ orderOf y) (hy : orderOf y ≠ 0) : x ∈ Subgroup.zpowers y := by
  haveI : NeZero (orderOf y) := ⟨hy⟩
  have hle : Subgroup.zpowers y ≤ rootsOfUnity (orderOf y) ℂ :=
    Subgroup.zpowers_le.mpr ((mem_rootsOfUnity _ _).mpr (pow_orderOf_eq_one y))
  have heq := Subgroup.eq_of_le_of_card_ge hle (by
    rw [Nat.card_zpowers]
    exact card_rootsOfUnity ℂ (orderOf y))
  rw [heq]
  exact (mem_rootsOfUnity _ _).mpr (orderOf_dvd_iff_pow_eq_one.mp h)

lemma mem_of_order_dvd (K : Subgroup prufer) {x y : prufer} (hy : y ∈ K)
    (h : orderOf (x : ℂˣ) ∣ orderOf (y : ℂˣ)) : x ∈ K := by
  have hy0 : orderOf (y : ℂˣ) ≠ 0 := by
    obtain ⟨n, hn⟩ := order_power y
    rw [hn]
    positivity
  obtain ⟨j, hj⟩ := mem_powers_of_dvd h hy0
  have he : y ^ j = x := by
    apply Subtype.ext
    simpa using hj
  rw [← he]
  exact K.zpow_mem hy _

lemma prufer_infinite : Infinite prufer := by
  by_contra! h
  let n := Nat.card prufer
  have hle := Nat.card_le_card_of_injective
    (Subgroup.inclusion (stage_le n)) (Subgroup.inclusion_injective (stage_le n))
  change Nat.card (rootsOfUnity (2 ^ n) ℂ) ≤ n at hle
  haveI : NeZero (2 ^ n : ℕ) := ⟨by positivity⟩
  rw [Complex.card_rootsOfUnity] at hle
  exact (n.lt_two_pow_self).not_ge hle

end OMA.X_mo_177482

open OMA.X_mo_177482

theorem OMA.solution : type_of% @OMA.S_mo_177482.main := by
  refine ⟨prufer, prufer_infinite, fun H K => ?_⟩
  by_cases h : H ≤ K
  · exact Or.inl h
  · right
    change ¬ (∀ x, x ∈ H → x ∈ K) at h
    push Not at h
    obtain ⟨x, hxH, hxK⟩ := h
    intro y hy
    obtain ⟨m, hm⟩ := order_power x
    obtain ⟨n, hn⟩ := order_power y
    have hnm : n ≤ m := by
      by_contra! hn'
      apply hxK
      exact mem_of_order_dvd K hy (by rw [hm, hn]; exact pow_dvd_pow 2 hn'.le)
    exact mem_of_order_dvd H hxH (by rw [hn, hm]; exact pow_dvd_pow 2 hnm)
