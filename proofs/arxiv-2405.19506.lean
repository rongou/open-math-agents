import OMAStatements.S_arxiv_2405_19506

open MulAction

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  intro p hp W hfinite hnonempty G
  obtain ⟨w⟩ := hnonempty
  have hSylow : (∃ n : ℕ, Nat.card W = p ^ n) → IsPretransitive G W →
      ∀ P : Sylow p G, IsPretransitive (P : Subgroup G) W := by
    rintro ⟨n, hW⟩ hG P
    let _ : IsPretransitive G W := hG
    let K := stabilizer G w
    let S : Subgroup G := P
    have hK : K.index = p ^ n := (index_stabilizer_of_transitive G w).trans hW
    have hmul : K.relIndex S * S.index = (K ⊓ S).index := by
      rw [← Subgroup.inf_relIndex_right K S, Subgroup.relIndex_mul_index inf_le_right]
    have hdvd : p ^ n ∣ K.relIndex S * S.index := by
      rw [hmul, ← hK]
      exact Subgroup.index_dvd_of_le inf_le_left
    have hcop : Nat.Coprime S.index (p ^ n) :=
      (Fact.out : p.Prime).coprime_pow_of_not_dvd P.not_dvd_index
    have hpow : p ^ n ∣ K.relIndex S := hcop.symm.dvd_of_dvd_mul_right hdvd
    have horbit : K.relIndex S = (orbit S w).ncard := index_stabilizer S w
    rw [horbit, ← hW] at hpow
    apply (isPretransitive_iff_orbit_eq_univ w).mpr
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ Set.finite_univ
    rw [Set.ncard_univ]
    exact Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr (nonempty_orbit w)) hpow
  refine ⟨⟨?_, ?_⟩, hSylow⟩
  · rintro ⟨H, hH, ht⟩
    let _ : IsPretransitive H W := ht
    refine ⟨?_, ⟨?_⟩⟩
    · rw [← index_stabilizer_of_transitive H w]
      exact hH.index (stabilizer H w)
    · intro x y
      obtain ⟨h, hh⟩ := exists_smul_eq H x y
      exact ⟨h.val, hh⟩
  · rintro ⟨hW, hG⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    exact ⟨P, P.isPGroup', hSylow hW hG P⟩
