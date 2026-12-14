import OMAStatements.S_mo_426101

open OMA.S_mo_426101

namespace OMA.P_mo_426101

variable {ι R M N : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

noncomputable def c (a : ι) : ι → ℤ := (b.exists_root_eq_sum_int a).choose

lemma expand (a : ι) : P.root a = ∑ i ∈ b.support, c b a i • P.root i :=
  (b.exists_root_eq_sum_int a).choose_spec.2.2

lemma unique (a : ι) (f : ι → ℤ) (h : P.root a = ∑ i ∈ b.support, f i • P.root i)
    (i : ι) (hi : i ∈ b.support) : c b a i = f i :=
  linearIndepOn_finset_iffₛ.mp (b.linearIndepOn_root.restrict_scalars' ℤ) _ _
    ((expand b a).symm.trans h) i hi

lemma simple (a i : ι) (ha : a ∈ b.support) (hi : i ∈ b.support) :
    c b a i = if i = a then 1 else 0 := by
  apply unique b a (fun j => if j = a then 1 else 0) _ i hi
  simp [Finset.sum_ite_eq', ha]

lemma positive (a : ι) (ha : b.IsPos a) (i : ι) : 0 ≤ c b a i := by
  rcases (b.exists_root_eq_sum_int a).choose_spec.2.1 with h | h
  · exact h.le i
  · have hh := Finset.sum_nonpos (s := b.support) (fun j _ => h.le j)
    rw [b.isPos_iff, b.height_eq_sum (expand b a)] at ha
    exact False.elim (not_lt_of_ge hh ha)

lemma pos_of_nonneg (a : ι) (h : ∀ i ∈ b.support, 0 ≤ c b a i) : b.IsPos a := by
  rw [b.isPos_iff', b.height_eq_sum (expand b a)]
  exact Finset.sum_nonneg h

lemma levi_iff (K : Finset ι) (hK : K ⊆ b.support) (a : ι) :
    a ∈ leviRoots P K ↔ ∀ i ∈ b.support, i ∉ K → c b a i = 0 := by
  change P.root a ∈ Submodule.span ℤ (P.root '' (K : Set ι)) ↔ _
  rw [Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨f, hf⟩ i hi hik
    have he : P.root a = ∑ j ∈ b.support, (if j ∈ K then f j else 0) • P.root j := by
      rw [← hf, ← Finset.sum_subset hK (fun j _ hj => by simp [hj])]
      exact Finset.sum_congr rfl (fun j hj => by simp [hj])
    simpa [hik] using unique b a _ he i hi
  · intro h
    refine ⟨c b a, ?_⟩
    rw [expand b a]
    exact Finset.sum_subset hK (fun i hi hik => by simp [h i hi hik])

lemma transform (K : Finset ι) (hK : K ⊆ b.support) (w : P.weylGroup) (a : ι)
    (ha : a ∈ leviRoots P K) (i : ι) (hi : i ∈ b.support) :
    c b (P.weylGroupToPerm w a) i =
      ∑ j ∈ K, c b a j * c b (P.weylGroupToPerm w j) i := by
  have he : P.root a = ∑ j ∈ K, c b a j • P.root j := by
    rw [expand b a]
    exact (Finset.sum_subset hK (fun j hj hjK => by simp [(levi_iff b K hK a).mp ha j hj hjK])).symm
  apply unique b _ _ _ i hi
  calc
    P.root (P.weylGroupToPerm w a) = w • P.root a := (P.weylGroup_apply_root w a).symm
    _ = ∑ j ∈ K, c b a j • P.root (P.weylGroupToPerm w j) := by
      rw [he, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← P.weylGroup_apply_root, smul_comm]
    _ = ∑ i ∈ b.support, (∑ j ∈ K, c b a j * c b (P.weylGroupToPerm w j) i) • P.root i := by
      simp_rw [expand b (P.weylGroupToPerm w _), Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_smul]

lemma pos_transform (K : Finset ι) (hK : K ⊆ b.support) (w : P.weylGroup)
    (hw : ∀ j ∈ K, b.IsPos (P.weylGroupToPerm w j)) (a : ι)
    (ha : a ∈ leviRoots P K) (hp : b.IsPos a) : b.IsPos (P.weylGroupToPerm w a) := by
  apply pos_of_nonneg b
  intro i hi
  rw [transform b K hK w a ha i hi]
  exact Finset.sum_nonneg (fun j hj => mul_nonneg (positive b a hp j) (positive b _ (hw j hj) i))

lemma inter_mem (I J : Finset ι) (w : P.weylGroup) (i : ι) :
    i ∈ intersectType P I J w ↔ i ∈ I ∧ P.weylGroupToPerm w⁻¹ i ∈ J := by
  unfold intersectType
  simp only [Finset.mem_filter]

lemma transfer (I J : Finset ι) (hI : I ⊆ b.support) (hJ : J ⊆ b.support)
    (w : P.weylGroup) (hw : IsDoubleReduced b I J w) (a : ι)
    (ha : a ∈ leviRoots P I) (hb : P.weylGroupToPerm w⁻¹ a ∈ leviRoots P J)
    (hp : b.IsPos a) : a ∈ leviRoots P (intersectType P I J w) := by
  have hq := pos_transform b I hI w⁻¹ hw.1 a ha hp
  have hcancel (j : ι) : P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ j) = j := by
    rw [map_inv]
    exact (P.weylGroupToPerm w).apply_symm_apply j
  have hKI : intersectType P I J w ⊆ b.support := fun i hi => hI ((inter_mem I J w i).mp hi).1
  apply (levi_iff b _ hKI a).mpr
  intro i hi hn
  by_contra hci
  have hiI : i ∈ I := by by_contra hnI; exact hci ((levi_iff b I hI a).mp ha i hi hnI)
  have hci' : 0 < c b a i := lt_of_le_of_ne (positive b a hp i) (Ne.symm hci)
  have hv : P.weylGroupToPerm w⁻¹ i ∈ leviRoots P J := by
    apply (levi_iff b J hJ _).mpr
    intro j hj hjJ
    have he := (levi_iff b J hJ _).mp hb j hj hjJ
    rw [transform b I hI w⁻¹ a ha j hj] at he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk => mul_nonneg (positive b a hp k) (positive b _ (hw.1 k hk) j))).mp he i hiI
    exact (mul_eq_zero.mp hz).resolve_left hci
  have hh : (1 : ℤ) = ∑ j ∈ J, c b (P.weylGroupToPerm w⁻¹ i) j * b.height (P.weylGroupToPerm w j) := by
    have he := b.height_eq_sum (expand b i)
    rw [b.height_one_of_mem_support hi] at he
    rw [he]
    calc
      _ = ∑ k ∈ b.support, ∑ j ∈ J, c b (P.weylGroupToPerm w⁻¹ i) j * c b (P.weylGroupToPerm w j) k := by
        apply Finset.sum_congr rfl
        intro k hk
        have ht := transform b J hJ w _ hv k hk
        rwa [hcancel] at ht
      _ = _ := by rw [Finset.sum_comm]; simp_rw [b.height_eq_sum (expand b (P.weylGroupToPerm w _)), Finset.mul_sum]
  have hnon (j : ι) (hj : j ∈ J) : 0 ≤ c b (P.weylGroupToPerm w⁻¹ i) j * b.height (P.weylGroupToPerm w j) :=
    mul_nonneg (positive b _ (hw.1 i hiI) j) (le_of_lt (hw.2 j hj))
  have hex : ∃ j ∈ J, 0 < c b (P.weylGroupToPerm w⁻¹ i) j * b.height (P.weylGroupToPerm w j) := by
    by_contra! hc
    have := Finset.sum_nonpos hc
    omega
  obtain ⟨j, hj, hjp⟩ := hex
  have hjle := Finset.single_le_sum hnon hj
  rw [← hh] at hjle
  have hcj : c b (P.weylGroupToPerm w⁻¹ i) j = 1 := by
    have := positive b _ (hw.1 i hiI) j
    have : 0 < b.height (P.weylGroupToPerm w j) := hw.2 j hj
    nlinarith
  have hz (k : ι) (hk : k ∈ J) (hne : k ≠ j) : c b (P.weylGroupToPerm w⁻¹ i) k = 0 := by
    have hsum := Finset.sum_erase_add (f := fun k => c b (P.weylGroupToPerm w⁻¹ i) k * b.height (P.weylGroupToPerm w k)) J hj
    have hnn (l : ι) (hl : l ∈ J.erase j) := hnon l (Finset.mem_of_mem_erase hl)
    have hle := Finset.single_le_sum hnn (Finset.mem_erase.mpr ⟨hne, hk⟩)
    have hpos : 0 < b.height (P.weylGroupToPerm w k) := hw.2 k hk
    have := hnon k hk
    have := positive b _ (hw.1 i hiI) k
    nlinarith
  have he : P.root (P.weylGroupToPerm w⁻¹ i) = P.root j := by
    rw [expand b]
    rw [Finset.sum_eq_single_of_mem j (hJ hj)]
    · rw [hcj, one_smul]
    · intro k hk hne
      by_cases hkJ : k ∈ J
      · rw [hz k hkJ hne, zero_smul]
      · rw [(levi_iff b J hJ _).mp hv k hk hkJ, zero_smul]
  exact hn ((inter_mem I J w i).mpr ⟨hiI, (P.root.injective he).symm ▸ hj⟩)


lemma cancel (w : P.weylGroup) (a : ι) :
    P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ a) = a := by
  rw [map_inv]
  exact (P.weylGroupToPerm w).apply_symm_apply a

lemma neg_levi (K : Finset ι) (a : ι) :
    letI := P.indexNeg
    (-a) ∈ leviRoots P K ↔ a ∈ leviRoots P K := by
  letI := P.indexNeg
  change P.root (-a) ∈ Submodule.span ℤ _ ↔ P.root a ∈ Submodule.span ℤ _
  have he : P.root (-a) = -P.root a := by simp
  rw [he, neg_mem_iff]

lemma neg_perm (w : P.weylGroup) (a : ι) :
    letI := P.indexNeg
    P.weylGroupToPerm w (-a) = -P.weylGroupToPerm w a := by
  letI := P.indexNeg
  apply P.root.injective
  have hn (x : ι) : P.root (-x) = -P.root x := by simp
  calc
    P.root (P.weylGroupToPerm w (-a)) = w • P.root (-a) := (P.weylGroup_apply_root w (-a)).symm
    _ = -(w • P.root a) := by rw [hn, smul_neg]
    _ = P.root (-P.weylGroupToPerm w a) := by rw [hn, P.weylGroup_apply_root]

lemma same_sign (K : Finset ι) (hK : K ⊆ b.support) (w : P.weylGroup)
    (hw : ∀ j ∈ K, b.IsPos (P.weylGroupToPerm w j)) (a : ι)
    (ha : a ∈ leviRoots P K) : b.IsPos (P.weylGroupToPerm w a) ↔ b.IsPos a := by
  letI := P.indexNeg
  refine ⟨fun h => ?_, pos_transform b K hK w hw a ha⟩
  by_contra hn
  have hp := pos_transform b K hK w hw (-a) ((neg_levi K a).mpr ha) ((RootPairing.Base.IsPos.neg_iff_not b a).mpr hn)
  rw [neg_perm, RootPairing.Base.IsPos.neg_iff_not] at hp
  exact hp h

lemma intersection (I J : Finset ι) (hI : I ⊆ b.support) (hJ : J ⊆ b.support)
    (w : P.weylGroup) (hw : IsDoubleReduced b I J w) (a : ι) :
    (a ∈ leviRoots P I ∧ P.weylGroupToPerm w⁻¹ a ∈ leviRoots P J) ↔
      a ∈ leviRoots P (intersectType P I J w) := by
  letI := P.indexNeg
  constructor
  · rintro ⟨ha,hb⟩
    by_cases hp : b.IsPos a
    · exact transfer b I J hI hJ w hw a ha hb hp
    · apply (neg_levi _ a).mp
      apply transfer b I J hI hJ w hw (-a) ((neg_levi I a).mpr ha) _ ((RootPairing.Base.IsPos.neg_iff_not b a).mpr hp)
      rw [neg_perm]
      exact (neg_levi J _).mpr hb
  · intro h
    have hKI : intersectType P I J w ⊆ I := fun i hi => ((inter_mem I J w i).mp hi).1
    refine ⟨Submodule.span_mono (Set.image_mono hKI) h, ?_⟩
    obtain ⟨f, hf⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℤ).mp h
    change P.root (P.weylGroupToPerm w⁻¹ a) ∈ Submodule.span ℤ _
    rw [← P.weylGroup_apply_root, ← hf, Finset.smul_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [smul_comm, P.weylGroup_apply_root]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨_, ((inter_mem I J w i).mp hi).2, rfl⟩

lemma flag_count (K : Finset ι) :
    flagDim b K + (posLeviFinset b K).card = (posRootFinset b).card := by
  classical
  letI := P.indexNeg
  let s := (Finset.univ : Finset ι).filter (fun a => b.IsPos a ∧ a ∉ leviRoots P K)
  have he : flagDim b K = s.card := by
    unfold flagDim
    apply Finset.card_bijective (fun a : ι => -a) (Function.Involutive.bijective (fun x : ι => neg_neg x))
    intro a
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, parabolicRoots,
      Set.mem_setOf_eq, not_or, RootPairing.Base.IsPos.neg_iff_not, neg_levi (P := P) K a]
  have he' : s = (posRootFinset b).filter (fun a => a ∉ leviRoots P K) := by
    ext; simp [s, posRootFinset, and_comm]
  have hf : posLeviFinset b K = (posRootFinset b).filter (fun a => a ∈ leviRoots P K) := by
    ext; simp [posRootFinset, posLeviFinset, and_comm]
  rw [he, he', hf, add_comm]
  exact Finset.card_filter_add_card_filter_not _

lemma dim_formula (I J : Finset ι) (hI : I ⊆ b.support) (hJ : J ⊆ b.support)
    (w : P.weylGroup) (hw : IsDoubleReduced b I J w) :
    orbitDim b I J w = weylLength b w + flagDim b (intersectType P I J w) := by
  classical
  let s := (Finset.univ : Finset ι).filter (fun a => b.IsPos a ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ a))
  let t := (Finset.univ : Finset ι).filter (fun a => a ∉ parabolicRoots b (intersectType P I J w))
  have he : (Finset.univ : Finset ι).filter (fun a =>
      ¬ (a ∈ parabolicRoots b I ∧ P.weylGroupToPerm w⁻¹ a ∈ parabolicRoots b J)) = s ∪ t := by
    ext a
    have h₁ (h : a ∈ leviRoots P I) := same_sign b I hI w⁻¹ hw.1 a h
    have h₂ (h : P.weylGroupToPerm w⁻¹ a ∈ leviRoots P J) := same_sign b J hJ w hw.2 _ h
    have h₃ := intersection b I J hI hJ w hw a
    simp [cancel] at h₂
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      parabolicRoots, Set.mem_setOf_eq]
    tauto
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp [s] at ha
    exact (Finset.mem_filter.mp hb).2 (Or.inl ha.1)
  have ho : orbitDim b I J w = (s ∪ t).card := by
    unfold orbitDim
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hh := Finset.ext_iff.mp he a
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hh
  have hs : weylLength b w = s.card := by
    unfold weylLength s
    congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have ht : flagDim b (intersectType P I J w) = t.card := by
    unfold flagDim t
    congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ho, hs, ht, Finset.card_union_of_disjoint hd]

lemma dim_bound (I J : Finset ι) (w : P.weylGroup) :
    orbitDim b I J w ≤ flagDim b I + flagDim b J := by
  classical
  let s := (Finset.univ : Finset ι).filter (fun a => a ∉ parabolicRoots b I)
  let t := (Finset.univ : Finset ι).filter (fun a => P.weylGroupToPerm w⁻¹ a ∉ parabolicRoots b J)
  have he : t.card = flagDim b J := by
    unfold flagDim
    apply Finset.card_bijective (P.weylGroupToPerm w⁻¹) (Equiv.bijective _)
    intro a
    simp [t]
  have hf : (Finset.univ : Finset ι).filter (fun a =>
      ¬ (a ∈ parabolicRoots b I ∧ P.weylGroupToPerm w⁻¹ a ∈ parabolicRoots b J)) = s ∪ t := by
    ext a
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have ho : orbitDim b I J w = (s ∪ t).card := by
    unfold orbitDim
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hh := Finset.ext_iff.mp hf a
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hh
  have hs : flagDim b I = s.card := by
    unfold flagDim s
    congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ho, hs, ← he]
  exact Finset.card_union_le _ _

end OMA.P_mo_426101

open OMA.P_mo_426101

theorem OMA.solution : type_of% @OMA.S_mo_426101.main := by
  classical
  intro ι R M N _ _ _ _ _ _ _ _ P b I J hI hJ
  have hflag : flagDim b ∅ = (posRootFinset b).card := by
    have hh := flag_count b ∅
    have he : posLeviFinset b ∅ = ∅ := by
      ext a
      simp [posLeviFinset, leviRoots, P.ne_zero]
    simpa [he] using hh
  refine ⟨fun w hw => ?_, fun w => ?_, ?_⟩
  · have h := dim_formula b I J hI hJ w hw
    have hc := flag_count b (intersectType P I J w)
    exact ⟨intersection b I J hI hJ w hw, h, by omega, by omega, dim_bound b I J w⟩
  · have hw : IsDoubleReduced b ∅ ∅ w := by simp [IsDoubleReduced]
    have he : intersectType P ∅ ∅ w = ∅ := by simp [intersectType]
    exact ⟨hw, by rw [dim_formula b ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) w hw, he, hflag]⟩
  · have hw : IsDoubleReduced b I J 1 := by
      simp only [IsDoubleReduced, inv_one, map_one, Equiv.Perm.one_apply]
      exact ⟨fun a ha => b.isPos_of_mem_support (hI ha), fun a ha => b.isPos_of_mem_support (hJ ha)⟩
    have hl : weylLength b 1 = 0 := by simp [weylLength]
    have he : intersectType P I J 1 = I ∩ J := by ext; simp [intersectType]
    exact ⟨hw, hl, by rw [dim_formula b I J hI hJ 1 hw, hl, he, zero_add]⟩
