import OMAReductions.R_mo_194281_R1
import Mathlib

namespace OMA.P_mo_194281_R1_H1

open OMA.S_mo_194281

/-- A family of pairwise disjoint basic boxes whose union equals `X`. -/
def IsDisjointBasicFamily (F : Set (Set (ℕ → WithTop ℕ))) (X : Set (ℕ → WithTop ℕ)) : Prop :=
  (∀ E ∈ F, IsBasicBox E) ∧ ⋃₀ F = X ∧ ∀ E₁ ∈ F, ∀ E₂ ∈ F, E₁ ≠ E₂ → Disjoint E₁ E₂

private lemma natCast_eq_some (n : ℕ) : (n : WithTop ℕ) = WithTop.some n := by
  simp

private lemma natCast_le_some (m k : ℕ) : ((m : WithTop ℕ) ≤ WithTop.some k) ↔ m ≤ k := by
  rw [natCast_eq_some, WithTop.coe_le_coe]

private lemma some_eq_natCast (k n : ℕ) : (WithTop.some k = (n : WithTop ℕ)) ↔ k = n := by
  rw [natCast_eq_some, WithTop.coe_eq_coe]

lemma isBasic_inter {U V : Set (WithTop ℕ)} (hU : IsBasic U) (hV : IsBasic V)
    (hne : (U ∩ V).Nonempty) : IsBasic (U ∩ V) := by
  rcases hU with ⟨n, rfl⟩ | ⟨m₁, rfl⟩
  · rcases hne with ⟨x, hxU, hxV⟩
    simp only [Set.mem_singleton_iff] at hxU
    subst hxU
    refine Or.inl ⟨n, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hxV⟩⟩
  · rcases hV with ⟨n, rfl⟩ | ⟨m₂, rfl⟩
    · rcases hne with ⟨x, hxU, hxV⟩
      simp only [Set.mem_singleton_iff] at hxV
      subst hxV
      refine Or.inl ⟨n, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hxU, h⟩⟩
    · refine Or.inr ⟨max m₁ m₂, ?_⟩
      ext y
      cases y with
      | top => simp
      | coe k =>
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, natCast_le_some, max_le_iff]

lemma isBasic_diff_decomp {U V : Set (WithTop ℕ)} (hU : IsBasic U) (hV : IsBasic V) :
    ∃ F : Set (Set (WithTop ℕ)),
      (∀ W ∈ F, IsBasic W) ∧ ⋃₀ F = U \ V ∧
      ∀ W₁ ∈ F, ∀ W₂ ∈ F, W₁ ≠ W₂ → Disjoint W₁ W₂ := by
  rcases hU with ⟨n, rfl⟩ | ⟨m, rfl⟩
  · by_cases hn : ((n : WithTop ℕ) ∈ V)
    · refine ⟨∅, by simp, ?_, by simp⟩
      ext x
      simp only [Set.sUnion_empty, Set.mem_empty_iff_false, Set.mem_sdiff,
        Set.mem_singleton_iff, false_iff, not_and]
      rintro rfl
      exact not_not.mpr hn
    · refine ⟨{{(n : WithTop ℕ)}}, ?_, ?_, ?_⟩
      · intro W hW
        simp only [Set.mem_singleton_iff] at hW
        exact hW ▸ Or.inl ⟨n, rfl⟩
      · ext x
        simp only [Set.sUnion_singleton, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h => ⟨h, h ▸ hn⟩, fun h => h.1⟩
      · intro W₁ hW₁ W₂ hW₂ hne
        simp only [Set.mem_singleton_iff] at hW₁ hW₂
        exact (hne (hW₁.trans hW₂.symm)).elim
  · rcases hV with ⟨n, rfl⟩ | ⟨m₂, rfl⟩
    · by_cases hmn : n < m
      · refine ⟨{{x : WithTop ℕ | (m : WithTop ℕ) ≤ x}}, ?_, ?_, ?_⟩
        · intro W hW
          simp only [Set.mem_singleton_iff] at hW
          exact hW ▸ Or.inr ⟨m, rfl⟩
        · ext x
          simp only [Set.sUnion_singleton, Set.mem_sdiff, Set.mem_ofPred_eq,
            Set.mem_singleton_iff]
          refine ⟨fun hx => ⟨hx, ?_⟩, fun h => h.1⟩
          rintro rfl
          have hle : m ≤ n := by exact_mod_cast hx
          omega
        · intro W₁ hW₁ W₂ hW₂ hne
          simp only [Set.mem_singleton_iff] at hW₁ hW₂
          exact (hne (hW₁.trans hW₂.symm)).elim
      · push Not at hmn
        let F : Set (Set (WithTop ℕ)) :=
          ((fun k : ℕ => ({(k : WithTop ℕ)} : Set (WithTop ℕ))) '' {k : ℕ | m ≤ k ∧ k < n}) ∪
          {{x : WithTop ℕ | ((n + 1 : ℕ) : WithTop ℕ) ≤ x}}
        refine ⟨F, ?_, ?_, ?_⟩
        · intro W hW
          rcases hW with ⟨k, _, rfl⟩ | hW
          · exact Or.inl ⟨k, rfl⟩
          · simp only [Set.mem_singleton_iff] at hW
            exact hW ▸ Or.inr ⟨n + 1, rfl⟩
        · ext x
          cases x with
          | top =>
            simp only [F, Set.mem_sUnion, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
              Set.mem_singleton_iff, Set.mem_sdiff, le_top, true_and]
            constructor
            · intro _
              rw [natCast_eq_some]
              exact WithTop.top_ne_coe
            · intro _
              exact ⟨{x : WithTop ℕ | ((n + 1 : ℕ) : WithTop ℕ) ≤ x}, Or.inr rfl,
                Set.mem_ofPred_eq.mpr le_top⟩
          | coe k =>
            simp only [F, Set.mem_sUnion, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
              Set.mem_singleton_iff, Set.mem_sdiff, natCast_le_some, some_eq_natCast]
            constructor
            · rintro ⟨W, (⟨j, ⟨hmj, hjn⟩, rfl⟩ | rfl), hkW⟩
              · simp only [Set.mem_singleton_iff, some_eq_natCast] at hkW
                subst hkW
                exact ⟨hmj, by omega⟩
              · simp only [Set.mem_ofPred_eq, natCast_le_some] at hkW
                exact ⟨by omega, by omega⟩
            · rintro ⟨hmk, hkn⟩
              by_cases hlt : k < n
              · exact ⟨{(k : WithTop ℕ)}, Or.inl ⟨k, ⟨hmk, hlt⟩, rfl⟩,
                  Set.mem_singleton_iff.mpr ((some_eq_natCast k k).mpr rfl)⟩
              · exact ⟨{x : WithTop ℕ | ((n + 1 : ℕ) : WithTop ℕ) ≤ x}, Or.inr rfl,
                  Set.mem_ofPred_eq.mpr ((natCast_le_some (n + 1) k).mpr (by omega))⟩
        · intro W₁ hW₁ W₂ hW₂ hne
          rcases hW₁ with ⟨k₁, ⟨_, hk₁n⟩, rfl⟩ | hW₁ <;>
          rcases hW₂ with ⟨k₂, ⟨_, hk₂n⟩, rfl⟩ | hW₂
          · rw [Set.disjoint_left]
            intro x hx₁ hx₂
            simp only [Set.mem_singleton_iff] at hx₁ hx₂
            have heq : (k₁ : WithTop ℕ) = (k₂ : WithTop ℕ) := hx₁.symm.trans hx₂
            apply hne
            dsimp only
            rw [heq]
          · simp only [Set.mem_singleton_iff] at hW₂
            subst hW₂
            rw [Set.disjoint_left]
            intro x hx₁ hx₂
            simp only [Set.mem_singleton_iff] at hx₁
            subst hx₁
            simp only [Set.mem_ofPred_eq] at hx₂
            have hle : n + 1 ≤ k₁ := by exact_mod_cast hx₂
            omega
          · simp only [Set.mem_singleton_iff] at hW₁
            subst hW₁
            rw [Set.disjoint_left]
            intro x hx₁ hx₂
            simp only [Set.mem_singleton_iff] at hx₂
            subst hx₂
            simp only [Set.mem_ofPred_eq] at hx₁
            have hle : n + 1 ≤ k₂ := by exact_mod_cast hx₁
            omega
          · simp only [Set.mem_singleton_iff] at hW₁ hW₂
            exact (hne (hW₁.trans hW₂.symm)).elim
    · let F : Set (Set (WithTop ℕ)) :=
        (fun k : ℕ => ({(k : WithTop ℕ)} : Set (WithTop ℕ))) '' {k : ℕ | m ≤ k ∧ k < m₂}
      refine ⟨F, ?_, ?_, ?_⟩
      · intro W hW
        rcases hW with ⟨k, _, rfl⟩
        exact Or.inl ⟨k, rfl⟩
      · ext x
        cases x with
        | top =>
          simp only [F, Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff,
            le_top, not_true_eq_false, and_false, iff_false, not_exists, not_and]
          rintro W ⟨k, _, rfl⟩ htop
          simp only [Set.mem_singleton_iff, natCast_eq_some] at htop
          exact WithTop.top_ne_coe htop
        | coe k =>
          simp only [F, Set.mem_sUnion, Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff,
            natCast_le_some]
          constructor
          · rintro ⟨W, ⟨j, ⟨hmj, hjm₂⟩, rfl⟩, hkW⟩
            simp only [Set.mem_singleton_iff, some_eq_natCast] at hkW
            subst hkW
            exact ⟨hmj, by omega⟩
          · rintro ⟨hmk, hnot⟩
            exact ⟨{(k : WithTop ℕ)}, ⟨k, ⟨hmk, by omega⟩, rfl⟩,
              Set.mem_singleton_iff.mpr ((some_eq_natCast k k).mpr rfl)⟩
      · intro W₁ hW₁ W₂ hW₂ hne
        rcases hW₁ with ⟨k₁, _, rfl⟩
        rcases hW₂ with ⟨k₂, _, rfl⟩
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        simp only [Set.mem_singleton_iff] at hx₁ hx₂
        have heq : (k₁ : WithTop ℕ) = (k₂ : WithTop ℕ) := hx₁.symm.trans hx₂
        apply hne
        dsimp only
        rw [heq]

lemma box_diff {B B' : Set (ℕ → WithTop ℕ)} (hB : IsBasicBox B) (hB' : IsBasicBox B') :
    ∃ F : Set (Set (ℕ → WithTop ℕ)), IsDisjointBasicFamily F (B \ B') := by
  classical
  rcases hB with ⟨U, hU, rfl⟩
  rcases hB' with ⟨V, hV, rfl⟩
  let Fk : ℕ → Set (Set (WithTop ℕ)) :=
    fun k => Classical.choose (isBasic_diff_decomp (hU k) (hV k))
  have hFk : ∀ k, (∀ W ∈ Fk k, IsBasic W) ∧ ⋃₀ (Fk k) = U k \ V k ∧
      ∀ W₁ ∈ Fk k, ∀ W₂ ∈ Fk k, W₁ ≠ W₂ → Disjoint W₁ W₂ :=
    fun k => Classical.choose_spec (isBasic_diff_decomp (hU k) (hV k))
  let boxAt : ℕ → Set (WithTop ℕ) → Set (ℕ → WithTop ℕ) :=
    fun k W => Set.pi Set.univ (fun j => if j < k then U j ∩ V j else if j = k then W else U j)
  let F : Set (Set (ℕ → WithTop ℕ)) :=
    {E | ∃ k : ℕ, (∀ j < k, (U j ∩ V j).Nonempty) ∧ ∃ W ∈ Fk k, E = boxAt k W}
  refine ⟨F, ?_, ?_, ?_⟩
  · rintro E ⟨k, hne, W, hW, rfl⟩
    refine ⟨fun j => if j < k then U j ∩ V j else if j = k then W else U j, ?_, rfl⟩
    intro j
    dsimp only
    split_ifs with hlt heq
    · exact isBasic_inter (hU j) (hV j) (hne j hlt)
    · exact (hFk k).1 W hW
    · exact hU j
  · ext x
    simp only [Set.mem_sUnion, Set.mem_sdiff, Set.mem_univ_pi]
    constructor
    · rintro ⟨E, ⟨k, _, W, hW, rfl⟩, hxE⟩
      simp only [boxAt, Set.mem_univ_pi] at hxE
      have hxk : x k ∈ U k \ V k := by
        rw [← (hFk k).2.1]
        refine ⟨W, hW, ?_⟩
        have h := hxE k
        simp only [lt_irrefl, ↓reduceIte] at h
        exact h
      refine ⟨?_, ?_⟩
      · intro j
        have h := hxE j
        split_ifs at h with hlt heq
        · exact h.1
        · subst heq
          exact hxk.1
        · exact h
      · intro hVall
        exact hxk.2 (hVall k)
    · rintro ⟨hxU, hxnotV⟩
      have hex : ∃ j, x j ∉ V j := by
        by_contra hall
        push Not at hall
        exact hxnotV hall
      let k := Nat.find hex
      have hxk_notV : x k ∉ V k := Nat.find_spec hex
      have hlt_inV : ∀ j < k, x j ∈ V j := fun j hj => not_not.mp (Nat.find_min hex hj)
      have hxk_diff : x k ∈ ⋃₀ (Fk k) := by
        rw [(hFk k).2.1]
        exact ⟨hxU k, hxk_notV⟩
      rcases hxk_diff with ⟨W, hW, hxkW⟩
      refine ⟨boxAt k W, ⟨k, fun j hj => ⟨x j, hxU j, hlt_inV j hj⟩, W, hW, rfl⟩, ?_⟩
      simp only [boxAt, Set.mem_univ_pi]
      intro j
      split_ifs with hlt heq
      · exact ⟨hxU j, hlt_inV j hlt⟩
      · subst heq
        exact hxkW
      · exact hxU j
  · rintro E₁ ⟨k₁, _, W₁, hW₁, rfl⟩ E₂ ⟨k₂, _, W₂, hW₂, rfl⟩ hne
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hlt
    · rw [Set.disjoint_left]
      intro x hx₁ hx₂
      simp only [boxAt, Set.mem_univ_pi] at hx₁ hx₂
      have h₁ := hx₁ k₁
      simp only [lt_irrefl, ↓reduceIte] at h₁
      have h₂ := hx₂ k₁
      simp only [hlt, ↓reduceIte] at h₂
      have hdiff : x k₁ ∈ U k₁ \ V k₁ := by
        rw [← (hFk k₁).2.1]
        exact ⟨W₁, hW₁, h₁⟩
      exact hdiff.2 h₂.2
    · have hWne : W₁ ≠ W₂ := fun h => hne (by rw [h])
      have hdisj : Disjoint W₁ W₂ := (hFk k₁).2.2 W₁ hW₁ W₂ hW₂ hWne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      simp only [boxAt, Set.mem_univ_pi] at hx₁ hx₂
      have h₁ := hx₁ k₁
      have h₂ := hx₂ k₁
      simp only [lt_irrefl, ↓reduceIte] at h₁ h₂
      exact Set.disjoint_left.mp hdisj h₁ h₂
    · rw [Set.disjoint_left]
      intro x hx₁ hx₂
      simp only [boxAt, Set.mem_univ_pi] at hx₁ hx₂
      have h₁ := hx₁ k₂
      simp only [hlt, ↓reduceIte] at h₁
      have h₂ := hx₂ k₂
      simp only [lt_irrefl, ↓reduceIte] at h₂
      have hdiff : x k₂ ∈ U k₂ \ V k₂ := by
        rw [← (hFk k₂).2.1]
        exact ⟨W₂, hW₂, h₂⟩
      exact hdiff.2 h₁.2

lemma family_diff_box {F : Set (Set (ℕ → WithTop ℕ))} {X B' : Set (ℕ → WithTop ℕ)}
    (hF : IsDisjointBasicFamily F X) (hB' : IsBasicBox B') :
    ∃ F' : Set (Set (ℕ → WithTop ℕ)), IsDisjointBasicFamily F' (X \ B') := by
  classical
  let G : Set (ℕ → WithTop ℕ) → Set (Set (ℕ → WithTop ℕ)) :=
    fun E => if h : IsBasicBox E then Classical.choose (box_diff h hB') else ∅
  have hG : ∀ E ∈ F, IsDisjointBasicFamily (G E) (E \ B') := by
    intro E hE
    have hEb : IsBasicBox E := hF.1 E hE
    simpa [G, hEb] using Classical.choose_spec (box_diff hEb hB')
  refine ⟨⋃ E ∈ F, G E, ?_, ?_, ?_⟩
  · intro A hA
    simp only [Set.mem_iUnion] at hA
    rcases hA with ⟨E, hE, hAE⟩
    exact (hG E hE).1 A hAE
  · ext x
    simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro ⟨A, ⟨E, hE, hAE⟩, hxA⟩
      have hx : x ∈ E \ B' := by
        rw [← (hG E hE).2.1]
        exact ⟨A, hAE, hxA⟩
      refine ⟨?_, hx.2⟩
      rw [← hF.2.1]
      exact ⟨E, hE, hx.1⟩
    · rintro ⟨hxX, hxnotB'⟩
      rw [← hF.2.1] at hxX
      rcases hxX with ⟨E, hE, hxE⟩
      have hx : x ∈ ⋃₀ (G E) := by
        rw [(hG E hE).2.1]
        exact ⟨hxE, hxnotB'⟩
      rcases hx with ⟨A, hAE, hxA⟩
      exact ⟨A, ⟨E, hE, hAE⟩, hxA⟩
  · intro A₁ hA₁ A₂ hA₂ hne
    simp only [Set.mem_iUnion] at hA₁ hA₂
    rcases hA₁ with ⟨E₁, hE₁, hA₁E⟩
    rcases hA₂ with ⟨E₂, hE₂, hA₂E⟩
    by_cases hEeq : E₁ = E₂
    · subst hEeq
      exact (hG E₁ hE₁).2.2 A₁ hA₁E A₂ hA₂E hne
    · have hdisj : Disjoint E₁ E₂ := hF.2.2 E₁ hE₁ E₂ hE₂ hEeq
      have hsub₁ : A₁ ⊆ E₁ := by
        intro x hx
        have hx' : x ∈ E₁ \ B' := by
          rw [← (hG E₁ hE₁).2.1]
          exact ⟨A₁, hA₁E, hx⟩
        exact hx'.1
      have hsub₂ : A₂ ⊆ E₂ := by
        intro x hx
        have hx' : x ∈ E₂ \ B' := by
          rw [← (hG E₂ hE₂).2.1]
          exact ⟨A₂, hA₂E, hx⟩
        exact hx'.1
      exact hdisj.mono hsub₁ hsub₂

lemma box_diff_iUnion_lt {Bseq : ℕ → Set (ℕ → WithTop ℕ)} (hB : ∀ n, IsBasicBox (Bseq n))
    {B₀ : Set (ℕ → WithTop ℕ)} (hB₀ : IsBasicBox B₀) :
    ∀ k : ℕ, ∃ F : Set (Set (ℕ → WithTop ℕ)),
      IsDisjointBasicFamily F (B₀ \ ⋃ m < k, Bseq m)
  | 0 => by
    refine ⟨{B₀}, ?_, ?_, ?_⟩
    · intro E hE
      simp only [Set.mem_singleton_iff] at hE
      exact hE ▸ hB₀
    · simp
    · intro E₁ hE₁ E₂ hE₂ hne
      simp only [Set.mem_singleton_iff] at hE₁ hE₂
      exact (hne (hE₁.trans hE₂.symm)).elim
  | k + 1 => by
    obtain ⟨F, hF⟩ := box_diff_iUnion_lt hB hB₀ k
    obtain ⟨F', hF'⟩ := family_diff_box hF (hB k)
    refine ⟨F', ?_⟩
    have heq : (B₀ \ ⋃ m < k, Bseq m) \ Bseq k = B₀ \ ⋃ m < k + 1, Bseq m := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      constructor
      · rintro ⟨⟨hx₀, hlt⟩, hxk⟩
        refine ⟨hx₀, fun m hm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
        · exact hlt m h
        · exact hxk
      · rintro ⟨hx₀, hlt⟩
        exact ⟨⟨hx₀, fun m hm => hlt m (Nat.lt_succ_of_lt hm)⟩, hlt k (Nat.lt_succ_self k)⟩
    rwa [heq] at hF'

end OMA.P_mo_194281_R1_H1

theorem OMA.solution : OMA.R_mo_194281_R1.H1 := by
  classical
  open OMA.S_mo_194281 OMA.P_mo_194281_R1_H1 in
  intro C hCount hC hcover
  have hCne : C.Nonempty := by
    have hmem : (fun _ : ℕ => (0 : WithTop ℕ)) ∈ ⋃₀ C := by
      rw [hcover]
      exact Set.mem_univ _
    rcases hmem with ⟨B, hB, _⟩
    exact ⟨B, hB⟩
  obtain ⟨Bseq, hCeq⟩ := hCount.exists_eq_range hCne
  have hBseq : ∀ n, IsBasicBox (Bseq n) := fun n => hC _ (hCeq ▸ Set.mem_range_self n)
  let Dseq : ℕ → Set (Set (ℕ → WithTop ℕ)) :=
    fun n => Classical.choose (box_diff_iUnion_lt hBseq (hBseq n) n)
  have hDseq : ∀ n, IsDisjointBasicFamily (Dseq n) (Bseq n \ ⋃ m < n, Bseq m) :=
    fun n => Classical.choose_spec (box_diff_iUnion_lt hBseq (hBseq n) n)
  refine ⟨⋃ n : ℕ, Dseq n, ?_, ?_, ?_, ?_⟩
  · intro E hE
    simp only [Set.mem_iUnion] at hE
    rcases hE with ⟨n, hEn⟩
    exact (hDseq n).1 E hEn
  · ext x
    simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_univ, iff_true]
    have hmem : x ∈ ⋃₀ C := by
      rw [hcover]
      exact Set.mem_univ x
    rcases hmem with ⟨B, hB, hxB⟩
    rw [hCeq] at hB
    rcases hB with ⟨m, rfl⟩
    have hex : ∃ n, x ∈ Bseq n := ⟨m, hxB⟩
    let n := Nat.find hex
    have hxn : x ∈ Bseq n := Nat.find_spec hex
    have hlt : ∀ j < n, x ∉ Bseq j := fun j hj => Nat.find_min hex hj
    have hxD : x ∈ ⋃₀ (Dseq n) := by
      rw [(hDseq n).2.1]
      refine ⟨hxn, ?_⟩
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact hlt
    rcases hxD with ⟨E, hEn, hxE⟩
    exact ⟨E, ⟨n, hEn⟩, hxE⟩
  · intro E hE
    simp only [Set.mem_iUnion] at hE
    rcases hE with ⟨n, hEn⟩
    refine ⟨Bseq n, hCeq ▸ Set.mem_range_self n, ?_⟩
    intro x hx
    have hx' : x ∈ Bseq n \ ⋃ m < n, Bseq m := by
      rw [← (hDseq n).2.1]
      exact ⟨E, hEn, hx⟩
    exact hx'.1
  · intro E₁ hE₁ E₂ hE₂ hne
    simp only [Set.mem_iUnion] at hE₁ hE₂
    rcases hE₁ with ⟨n₁, hE₁⟩
    rcases hE₂ with ⟨n₂, hE₂⟩
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hlt
    · rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hx₁' : x ∈ Bseq n₁ \ ⋃ m < n₁, Bseq m := by
        rw [← (hDseq n₁).2.1]
        exact ⟨E₁, hE₁, hx₁⟩
      have hx₂' : x ∈ Bseq n₂ \ ⋃ m < n₂, Bseq m := by
        rw [← (hDseq n₂).2.1]
        exact ⟨E₂, hE₂, hx₂⟩
      exact hx₂'.2 (Set.mem_iUnion₂.mpr ⟨n₁, hlt, hx₁'.1⟩)
    · exact (hDseq n₁).2.2 E₁ hE₁ E₂ hE₂ hne
    · rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hx₁' : x ∈ Bseq n₁ \ ⋃ m < n₁, Bseq m := by
        rw [← (hDseq n₁).2.1]
        exact ⟨E₁, hE₁, hx₁⟩
      have hx₂' : x ∈ Bseq n₂ \ ⋃ m < n₂, Bseq m := by
        rw [← (hDseq n₂).2.1]
        exact ⟨E₂, hE₂, hx₂⟩
      exact hx₁'.2 (Set.mem_iUnion₂.mpr ⟨n₂, hlt, hx₂'.1⟩)
