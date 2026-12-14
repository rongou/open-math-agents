import OMAStatements.S_mo_117472

open OMA.S_mo_117472

namespace OMA.P_mo_117472

open CategoryTheory CategoryTheory.Limits

lemma d_succ (s : Bool) (n : ℕ) :
    (rowComplex s).d (n + 1) n = alternatingDifferential s n := by
  simp [rowComplex]

lemma alt_cases (s : Bool) (n : ℕ) :
    (alternatingDifferential s n = 𝟙 _ ∧ alternatingDifferential s (n + 1) = 0) ∨
      (alternatingDifferential s n = 0 ∧ alternatingDifferential s (n + 1) = 𝟙 _) := by
  unfold alternatingDifferential
  have hp : (n + 1) % 2 = 0 ↔ ¬ n % 2 = 0 := by omega
  cases s <;> by_cases hn : n % 2 = 0 <;> simp [hn, hp]

lemma hz (s : Bool) (n k : ℕ) (hk : (ComplexShape.down ℕ).next n = k)
    (h : (alternatingDifferential s n = 𝟙 _ ∧ (rowComplex s).d n k = 0) ∨
      (alternatingDifferential s n = 0 ∧ IsIso ((rowComplex s).d n k))) :
    IsZero ((rowComplex s).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n + 1) n k (ChainComplex.prev ℕ n) hk]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ShortComplex.exact_iff_epi _ h2]
    show Epi ((rowComplex s).d (n + 1) n)
    rw [d_succ, h1]
    exact @IsIso.epi_of_iso _ _ _ _ _ ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  · rw [ShortComplex.exact_iff_mono _ (show (rowComplex s).d (n + 1) n = 0 by rw [d_succ, h1]; rfl)]
    show Mono ((rowComplex s).d n k)
    infer_instance

lemma hz_succ (s : Bool) (m : ℕ) : IsZero ((rowComplex s).homology (m + 1)) := by
  apply hz s (m + 1) m (ChainComplex.next_nat_succ m)
  rcases alt_cases s m with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    refine ⟨h2, ?_⟩
    rw [d_succ, h1]
    exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  · left
    exact ⟨h2, by rw [d_succ, h1]; rfl⟩

end OMA.P_mo_117472

open CategoryTheory CategoryTheory.Limits OMA.P_mo_117472 in
theorem OMA.solution : type_of% @OMA.S_mo_117472.main := by
  refine ⟨fun n => ⟨rfl, ?_⟩, ?_, fun n => hz_succ false n, ?_⟩
  · refine ⟨⟨(1 / 2 : ℚ) • 𝟙 _, ?_, ?_⟩⟩ <;>
    · simp only [doubleMap, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      norm_num
  · intro n
    cases n with
    | zero =>
      exact hz true 0 0 ChainComplex.next_nat_zero
        (Or.inl ⟨by simp [alternatingDifferential], (rowComplex true).shape 0 0 (by simp)⟩)
    | succ m => exact hz_succ true m
  · have hφ : doubleMap false = 𝟙 _ + 𝟙 _ := by
      apply HomologicalComplex.hom_ext
      intro n
      simp [doubleMap, two_smul]
    refine ⟨((rowComplex false).isoHomologyπ 1 0 (by simp)
      (by rw [d_succ]; simp [alternatingDifferential]; rfl)).symm ≪≫ ChainComplex.cycles₀Iso _, ?_⟩
    rw [hφ, HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id,
      Preadditive.add_comp, Category.id_comp, Linear.comp_smul, Category.comp_id, two_smul]
