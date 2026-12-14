import OMAStatements.S_arxiv_2303_05626
import Mathlib

-- Proposition 3.5 of arXiv:2303.05626. Scaled basis vectors c e_s lie in the lattice when c kills
-- every s, giving full rank; points of degree at most 1 are zero; and if some s0 in S is not an
-- involution, every nonnegative point of degree at most 2 is killed by the nonzero functional
-- a_{s0} - a_{-s0} (or a_{s0} when -s0 is not in S), so those points span rank less than |S|.

namespace OMA.Proof_arxiv_2303_05626

open Module OMA.S_arxiv_2303_05626

open scoped Classical

variable {A : Type}

theorem rank_le (S : Finset A) (T : Set (S → ℤ)) :
    finrank ℤ (Submodule.span ℤ T) ≤ S.card := by
  have h := Submodule.finrank_le (Submodule.span ℤ T)
  simpa using h

variable [AddCommGroup A]

omit [AddCommGroup A] in
theorem rank_ge (S : Finset A) (T : Set (S → ℤ)) (c : ℤ) (hc : c ≠ 0)
    (h : ∀ s : S, (Pi.single s c : S → ℤ) ∈ T) :
    S.card ≤ finrank ℤ (Submodule.span ℤ T) := by
  have h1 := finrank_span_eq_card (Pi.linearIndependent_single_of_ne_zero (R := ℤ) (fun (_ : S) => hc))
  have h2 := Submodule.finrank_mono
    (Submodule.span_mono (R := ℤ) (Set.range_subset_iff.mpr h))
  simpa [h1] using h2

theorem sum_single (S : Finset A) (s : S) (c : ℤ) :
    ∑ t : S, (Pi.single s c : S → ℤ) t • (t : A) = c • (s : A) := by
  simp [Pi.single_apply, ite_smul]

theorem rank_low (S : Finset A) (c : ℕ) (hc : 0 < c) (h : ∀ s ∈ S, c • s = 0) :
    finrank ℤ (Submodule.span ℤ (lowDegree S c)) = S.card := by
  refine le_antisymm (rank_le S _) (rank_ge S _ (c : ℤ) (by exact_mod_cast hc.ne') ?_)
  intro s
  refine ⟨?_, ?_, ?_⟩
  · show ∑ t : S, (Pi.single s (c : ℤ) : S → ℤ) t • (t : A) = 0
    rw [sum_single, natCast_zsmul]
    exact h s s.2
  · intro t
    rw [Pi.single_apply]
    split_ifs
    · exact Int.natCast_nonneg c
    · exact le_refl 0
  · simp

theorem rank_lattice [Finite A] (S : Finset A) :
    finrank ℤ (Submodule.span ℤ (lattice S)) = S.card := by
  refine le_antisymm (rank_le S _) (rank_ge S _ (Nat.card A : ℤ)
    (by exact_mod_cast Nat.card_pos.ne') ?_)
  intro s
  show ∑ t : S, (Pi.single s (Nat.card A : ℤ) : S → ℤ) t • (t : A) = 0
  rw [sum_single, natCast_zsmul]
  exact card_nsmul_eq_zero'

theorem core (S : Finset A) (h0S : (0 : A) ∉ S) (a : S → ℤ) (ha : a ∈ lowDegree S 2) (u : S)
    (hu : 2 • (u : A) ≠ 0) (h1 : 1 ≤ a u) :
    ∃ t : S, (t : A) = -(u : A) ∧ a t = 1 ∧ a u = 1 := by
  obtain ⟨hL, h0, hd⟩ := ha
  have e1 : a u + ∑ s ∈ Finset.univ.erase u, a s = ∑ s, a s :=
    Finset.add_sum_erase _ _ (Finset.mem_univ u)
  have e2 : a u • (u : A) + ∑ s ∈ Finset.univ.erase u, a s • (s : A) = 0 := by
    rw [Finset.add_sum_erase _ (fun s : S => a s • (s : A)) (Finset.mem_univ u)]
    exact hL
  have hr0 : 0 ≤ ∑ s ∈ Finset.univ.erase u, a s := Finset.sum_nonneg (fun i _ => h0 i)
  push_cast at hd
  by_cases hr : ∑ s ∈ Finset.univ.erase u, a s = 0
  · exfalso
    have hz : ∑ s ∈ Finset.univ.erase u, a s • (s : A) = 0 :=
      Finset.sum_eq_zero (fun s hs => by
        rw [(Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).1 hr s hs, zero_smul])
    rw [hz, add_zero] at e2
    have h12 : a u = 1 ∨ a u = 2 := by omega
    rcases h12 with h | h <;> rw [h] at e2
    · rw [one_smul] at e2
      exact h0S (e2 ▸ u.2)
    · apply hu
      rw [two_nsmul]
      rw [two_zsmul] at e2
      exact e2
  · have hau : a u = 1 := by omega
    have hr1 : ∑ s ∈ Finset.univ.erase u, a s = 1 := by omega
    obtain ⟨t, ht, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    have e3 : a t + ∑ s ∈ (Finset.univ.erase u).erase t, a s = 1 := by
      rw [Finset.add_sum_erase _ _ ht]
      exact hr1
    have hr2 : 0 ≤ ∑ s ∈ (Finset.univ.erase u).erase t, a s :=
      Finset.sum_nonneg (fun i _ => h0 i)
    have hat : a t = 1 := by
      have := h0 t
      omega
    have hz2 : ∑ s ∈ (Finset.univ.erase u).erase t, a s = 0 := by omega
    have hz3 : ∑ s ∈ (Finset.univ.erase u).erase t, a s • (s : A) = 0 :=
      Finset.sum_eq_zero (fun s hs => by
        rw [(Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).1 hz2 s hs, zero_smul])
    rw [← Finset.add_sum_erase _ (fun s : S => a s • (s : A)) ht, hz3, hau, hat, one_smul,
      one_smul, add_zero] at e2
    exact ⟨t, by rw [eq_neg_iff_add_eq_zero, add_comm]; exact e2, hat, hau⟩

theorem low_one (S : Finset A) (h0S : (0 : A) ∉ S) (d : ℕ) (hd1 : d ≤ 1) (a : S → ℤ)
    (ha : a ∈ lowDegree S d) : a = 0 := by
  obtain ⟨hL, h0, hd⟩ := ha
  funext u
  rw [Pi.zero_apply]
  by_contra hne
  have e1 : a u + ∑ s ∈ Finset.univ.erase u, a s = ∑ s, a s :=
    Finset.add_sum_erase _ _ (Finset.mem_univ u)
  have e2 : a u • (u : A) + ∑ s ∈ Finset.univ.erase u, a s • (s : A) = 0 := by
    rw [Finset.add_sum_erase _ (fun s : S => a s • (s : A)) (Finset.mem_univ u)]
    exact hL
  have hr0 : 0 ≤ ∑ s ∈ Finset.univ.erase u, a s := Finset.sum_nonneg (fun i _ => h0 i)
  have hu0 := h0 u
  have hd' : ∑ s, a s ≤ 1 := le_trans hd (by exact_mod_cast hd1)
  have hau : a u = 1 := by omega
  have hr : ∑ s ∈ Finset.univ.erase u, a s = 0 := by omega
  have hz : ∑ s ∈ Finset.univ.erase u, a s • (s : A) = 0 :=
    Finset.sum_eq_zero (fun s hs => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).1 hr s hs, zero_smul])
  rw [hz, add_zero, hau, one_smul] at e2
  exact h0S (e2 ▸ u.2)

omit [AddCommGroup A] in
theorem rank_lt (S : Finset A) (T : Set (S → ℤ)) (φ : (S → ℤ) →ₗ[ℤ] ℤ)
    (hs : Function.Surjective φ) (hT : ∀ a ∈ T, φ a = 0) :
    finrank ℤ (Submodule.span ℤ T) < S.card := by
  have h1 := (LinearMap.ker φ).finrank_quotient_add_finrank
  rw [(φ.quotKerEquivOfSurjective hs).finrank_eq, finrank_self] at h1
  have h2 : Submodule.span ℤ T ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (fun a ha => LinearMap.mem_ker.2 (hT a ha))
  have h3 := Submodule.finrank_mono h2
  simp at h1
  omega

theorem not_two (S : Finset A) (h0S : (0 : A) ∉ S) (s0 : A) (hs0 : s0 ∈ S)
    (h2 : 2 • s0 ≠ 0) : finrank ℤ (Submodule.span ℤ (lowDegree S 2)) < S.card := by
  by_cases hneg : -s0 ∈ S
  · have hne : (⟨-s0, hneg⟩ : S) ≠ ⟨s0, hs0⟩ := by
      intro h
      have h' : -s0 = s0 := congrArg Subtype.val h
      apply h2
      rw [two_nsmul]
      nth_rewrite 1 [← h']
      exact neg_add_cancel s0
    obtain ⟨φ, hφ⟩ : ∃ φ : (S → ℤ) →ₗ[ℤ] ℤ, ∀ a, φ a = a ⟨s0, hs0⟩ - a ⟨-s0, hneg⟩ :=
      ⟨LinearMap.proj (⟨s0, hs0⟩ : S) - LinearMap.proj (⟨-s0, hneg⟩ : S), fun a => LinearMap.sub_apply _ _ a⟩
    refine rank_lt S _ φ (fun z => ⟨Pi.single (⟨s0, hs0⟩ : S) z, by
      rw [hφ, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero]⟩) ?_
    intro a ha
    have h0 := ha.2.1
    rw [hφ]
    by_cases h1 : 1 ≤ a ⟨s0, hs0⟩
    · obtain ⟨t, htA, hat, hau⟩ := core S h0S a ha ⟨s0, hs0⟩ h2 h1
      have ht : t = ⟨-s0, hneg⟩ := Subtype.ext htA
      rw [← ht, hat, hau, sub_self]
    · have hu0 : a ⟨s0, hs0⟩ = 0 := by
        have := h0 ⟨s0, hs0⟩
        omega
      by_cases h3 : 1 ≤ a ⟨-s0, hneg⟩
      · exfalso
        obtain ⟨t, htA, hat, -⟩ := core S h0S a ha ⟨-s0, hneg⟩
          (by
            show 2 • (-s0) ≠ 0
            rw [smul_neg, neg_ne_zero]
            exact h2) h3
        have ht : t = ⟨s0, hs0⟩ := Subtype.ext (by rw [htA]; exact neg_neg s0)
        rw [ht] at hat
        omega
      · have := h0 ⟨-s0, hneg⟩
        omega
  · obtain ⟨φ, hφ⟩ : ∃ φ : (S → ℤ) →ₗ[ℤ] ℤ, ∀ a, φ a = a ⟨s0, hs0⟩ :=
      ⟨LinearMap.proj (⟨s0, hs0⟩ : S), fun a => rfl⟩
    refine rank_lt S _ φ (fun z => ⟨Pi.single (⟨s0, hs0⟩ : S) z, by
      rw [hφ, Pi.single_eq_same]⟩) ?_
    intro a ha
    have h0 := ha.2.1
    rw [hφ]
    by_contra hne
    have h1 : 1 ≤ a ⟨s0, hs0⟩ := by
      have := h0 ⟨s0, hs0⟩
      omega
    obtain ⟨t, htA, -, -⟩ := core S h0S a ha ⟨s0, hs0⟩ h2 h1
    exact hneg (htA ▸ t.2)

theorem main_proof : ∀ (A : Type) [AddCommGroup A] [Finite A] (S : Finset A),
    S.Nonempty → (0 : A) ∉ S →
    (fullRankDegree S = 2 ↔ ∀ s ∈ S, 2 • s = 0) ∧
      ((¬ ∀ s ∈ S, 2 • s = 0) → 3 ≤ fullRankDegree S) := by
  intro A _ _ S hne h0S
  have hN : 0 < S.card := Finset.card_pos.2 hne
  have hP : ∀ d, HasFullRankDegreeLE S d ↔
      finrank ℤ (Submodule.span ℤ (lowDegree S d)) = S.card := fun d => by
    unfold HasFullRankDegreeLE
    rw [rank_lattice]
  have hlow : ∀ d ≤ 1, ¬ HasFullRankDegreeLE S d := by
    intro d hd
    rw [hP]
    have hb : Submodule.span ℤ (lowDegree S d) = ⊥ :=
      Submodule.span_eq_bot.2 (fun a ha => low_one S h0S d hd a ha)
    rw [hb, finrank_bot]
    omega
  have hcard : HasFullRankDegreeLE S (Nat.card A) :=
    (hP _).2 (rank_low S _ Nat.card_pos (fun s _ => card_nsmul_eq_zero'))
  have h2 : (∀ s ∈ S, 2 • s = 0) → HasFullRankDegreeLE S 2 := fun h =>
    (hP 2).2 (rank_low S 2 (by norm_num) h)
  have h2' : (¬ ∀ s ∈ S, 2 • s = 0) → ¬ HasFullRankDegreeLE S 2 := by
    intro h
    push Not at h
    obtain ⟨s0, hs0, hs2⟩ := h
    rw [hP]
    exact (not_two S h0S s0 hs0 hs2).ne
  have hmem : fullRankDegree S ∈ {d | HasFullRankDegreeLE S d} :=
    Nat.sInf_mem ⟨_, hcard⟩
  refine ⟨⟨fun h => ?_, fun hinv => ?_⟩, fun hinv => ?_⟩
  · by_contra hinv
    rw [h] at hmem
    exact h2' hinv hmem
  · have hle : fullRankDegree S ≤ 2 := Nat.sInf_le (h2 hinv)
    by_contra hlt
    exact hlow _ (by omega) hmem
  · by_contra hlt
    rcases (by omega : fullRankDegree S ≤ 1 ∨ fullRankDegree S = 2) with h | h
    · exact hlow _ h hmem
    · rw [h] at hmem
      exact h2' hinv hmem

end OMA.Proof_arxiv_2303_05626

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05626.main :=
  OMA.Proof_arxiv_2303_05626.main_proof
