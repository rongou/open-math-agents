import OMAStatements.S_mo_310129

open OMA.S_mo_310129

namespace OMA.P_mo_310129

lemma key {n : ℕ} (allowed : Fin n → Finset (Fin n)) :
    subsetCount allowed = ((assignments allowed).card : ℤ) := by
  classical
  unfold subsetCount assignments
  have h1 : ∀ S : Finset (Fin n), (∏ i, (((allowed i).filter (· ∉ S)).card : ℤ)) =
      ∑ f ∈ Fintype.piFinset allowed, (if (∀ i, f i ∉ S) then (1 : ℤ) else 0) := by
    intro S
    rw [← Nat.cast_prod, ← Fintype.card_piFinset, Finset.sum_boole]
    congr 2
    ext f
    simp only [Fintype.mem_piFinset, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    · intro h i
      exact ⟨h.1 i, h.2 i⟩
  have h2 : ∀ f : Fin n → Fin n,
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ S.card * (if (∀ i, f i ∉ S) then (1 : ℤ) else 0)) =
      if (∀ j, ∃ i, f i = j) then 1 else 0 := by
    intro f
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hT : (Finset.univ : Finset (Fin n)).powerset.filter (fun S => ∀ i, f i ∉ S) =
        (Finset.univ.filter (fun j => ∀ i, f i ≠ j)).powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, true_and,
        Finset.subset_iff, Finset.mem_univ]
      constructor
      · rintro ⟨-, h⟩ x hx i hix
        exact h i (hix ▸ hx)
      · intro h
        exact ⟨fun _ _ => trivial, fun i hi => h hi i rfl⟩
    rw [hT, Finset.sum_powerset_neg_one_pow_card]
    congr 1
    apply propext
    rw [Finset.filter_eq_empty_iff]
    constructor
    · intro h j
      by_contra hc
      push Not at hc
      exact h (Finset.mem_univ j) hc
    · intro h j _ hc
      obtain ⟨i, hi⟩ := h j
      exact hc i hi
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h2]
  rw [Finset.sum_boole]

end OMA.P_mo_310129

theorem OMA.solution : type_of% @OMA.S_mo_310129.main := by
  intro n allowed piece rank _
  classical
  have hf : (assignments allowed).filter (fun f => f piece = rank) =
      assignments (forceRank allowed piece rank) := by
    ext f
    simp only [assignments, forceRank, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun i => ⟨h1 i, fun hi => hi ▸ h3⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun i => (h1 i).1, h2⟩, (h1 piece).2 rfl⟩
  rw [hf, OMA.P_mo_310129.key, OMA.P_mo_310129.key]
  push_cast
  rfl
