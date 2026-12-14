import OMAStatements.S_mo_72007

namespace OrderedCechProof

open OMA.S_mo_72007

theorem mem_F {v : ℤ} {U : Set X} : v ∈ F U ↔ ∀ p : Fin 3, some p ∈ U → v = 0 := Iff.rfl

theorem gluing : ∀ (S : Set (Set X)), S.Nonempty →
    (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
    ∀ f : Set X → ℤ, (∀ U ∈ S, f U ∈ F U) →
    (∀ U ∈ S, ∀ V ∈ S, f U = f V) →
    ∃! v : ℤ, v ∈ F (⋃₀ S) ∧ ∀ U ∈ S, v = f U := by
  rintro S ⟨U0, hU0⟩ _ f hF hc
  refine ⟨f U0, ⟨?_, fun U hU => hc U0 hU0 U hU⟩, ?_⟩
  · rw [mem_F]
    intro p hp
    obtain ⟨U, hU, hpU⟩ := Set.mem_sUnion.mp hp
    rw [hc U0 hU0 U hU]
    exact mem_F.mp (hF U hU) p hpU
  · rintro v ⟨_, hv⟩
    exact hv U0 hU0

theorem isOpen_A (i : Fin 3) : IsOpen (A i) :=
  Or.inr (show none ∈ A i from fun h => by cases h)

theorem no_triple : ∀ i j k p : Fin 3, i < j → j < k → p ≠ i → p ≠ j → p ≠ k → False := by
  decide

theorem no_quad : ∀ i j k l : Fin 3, i < j → j < k → k < l → False := by decide

theorem no_triple2 : ∀ i j k : Fin 2, i < j → j < k → False := by decide

theorem main_proof :
    (∀ (S : Set (Set X)), S.Nonempty →
      (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      ∀ f : Set X → ℤ, (∀ U ∈ S, f U ∈ F U) →
      (∀ U ∈ S, ∀ V ∈ S, f U = f V) →
      ∃! v : ℤ, v ∈ F (⋃₀ S) ∧ ∀ U ∈ S, v = f U) ∧
    (∀ s v, Sec s v ↔ v ∈ F {x | ∀ i ∈ s, x ∈ A i}) ∧
    (∀ i, IsOpen (A i)) ∧ (∀ i, IsOpen (B i)) ∧
    (⋃ i, A i) = Set.univ ∧ (⋃ i, B i) = Set.univ ∧ (∀ i, B i ⊆ A (t i)) ∧
    ∃ z : Fin 3 → Fin 3 → Fin 3 → ℤ,
      (∀ i j k, i < j → j < k → Sec [i,j,k] (z i j k)) ∧
      (∀ i j k l, i < j → j < k → k < l → z j k l - z i k l + z i j l - z i j k = 0) ∧
      (¬ ∃ b : Fin 3 → Fin 3 → ℤ, (∀ i j, i < j → Sec [i,j] (b i j)) ∧
        ∀ i j k, i < j → j < k → z i j k = b j k - b i k + b i j) ∧
      (∀ i j k : Fin 2, i < j → j < k → z (t i) (t j) (t k) = 0) := by
  refine ⟨gluing, fun s v => Iff.rfl, isOpen_A, fun i => isOpen_A (t i), ?_, ?_,
    fun i x hx => hx, fun _ _ _ => 1, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases x with _ | p
    · exact ⟨0, fun h => by cases h⟩
    · refine ⟨p + 1, fun h => ?_⟩
      have h' : p = p + 1 := Option.some.inj h
      revert h'
      fin_cases p <;> decide
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases x with _ | p
    · exact ⟨0, fun h => by cases h⟩
    · fin_cases p
      · exact ⟨1, fun h => absurd (Option.some.inj h) (by decide)⟩
      · exact ⟨0, fun h => absurd (Option.some.inj h) (by decide)⟩
      · exact ⟨0, fun h => absurd (Option.some.inj h) (by decide)⟩
  · intro i j k hij hjk p hp
    exfalso
    have hA : ∀ m : Fin 3, some p ∈ A m → p ≠ m := fun m h e => h (by rw [e])
    exact no_triple i j k p hij hjk (hA i (hp i (by simp))) (hA j (hp j (by simp)))
      (hA k (hp k (by simp)))
  · intro i j k l hij hjk hkl
    exact (no_quad i j k l hij hjk hkl).elim
  · rintro ⟨b, hb, hz⟩
    have h := hz 0 1 2 (by decide) (by decide)
    have hA : ∀ p m : Fin 3, p ≠ m → some p ∈ A m := fun p m hpm h => hpm (Option.some.inj h)
    have e12 : b 1 2 = 0 := hb 1 2 (by decide) 0 (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact hA _ _ (by decide))
    have e02 : b 0 2 = 0 := hb 0 2 (by decide) 1 (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact hA _ _ (by decide))
    have e01 : b 0 1 = 0 := hb 0 1 (by decide) 2 (by
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact hA _ _ (by decide))
    rw [e12, e02, e01] at h
    norm_num at h
  · intro i j k hij hjk
    exact (no_triple2 i j k hij hjk).elim

end OrderedCechProof

theorem OMA.solution : type_of% @OMA.S_mo_72007.main := OrderedCechProof.main_proof
