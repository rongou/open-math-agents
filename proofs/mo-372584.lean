import OMAStatements.S_mo_372584
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace OMA.P_mo_372584

open OMA.S_mo_372584

private lemma toSubmodule_iSup_eq {K l M : Type*} {ι : Sort*} [Field K] [LieRing l]
    [LieAlgebra K l] [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
    (f : ι → LieSubmodule K l M) :
    (⨆ i, f i).toSubmodule = ⨆ i, (f i).toSubmodule := by
  apply le_antisymm
  · let S : Submodule K M := ⨆ i, (f i).toSubmodule
    let L : LieSubmodule K l M :=
      { S with
        lie_mem := fun {x v} hv => by
          have hmap : S.map (LieModule.toEnd K l M x) ≤ S := by
            rw [Submodule.map_iSup]
            refine iSup_le fun i => ?_
            rintro _ ⟨u, hu, rfl⟩
            exact le_iSup (fun j => (f j).toSubmodule) i ((f i).lie_mem hu)
          exact hmap ⟨v, hv, rfl⟩ }
    have hle : (⨆ i, f i) ≤ L := iSup_le fun i v hv =>
      le_iSup (fun j => (f j).toSubmodule) i hv
    exact fun v hv => hle hv
  · exact iSup_le fun i v hv => le_iSup f i hv

private lemma toSubmodule_sup_eq {K l M : Type*} [Field K] [LieRing l]
    [LieAlgebra K l] [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
    (U W : LieSubmodule K l M) :
    (U ⊔ W).toSubmodule = U.toSubmodule ⊔ W.toSubmodule := by
  apply le_antisymm
  · let S : Submodule K M := U.toSubmodule ⊔ W.toSubmodule
    let L : LieSubmodule K l M :=
      { S with
        lie_mem := fun {x v} hv => by
          rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
          rw [lie_add]
          exact Submodule.add_mem_sup (U.lie_mem hu) (W.lie_mem hw) }
    have hle : U ⊔ W ≤ L := sup_le (fun v hv => Submodule.mem_sup_left hv)
      (fun v hv => Submodule.mem_sup_right hv)
    exact fun v hv => hle hv
  · exact sup_le (fun v hv => le_sup_left (a := U) (b := W) hv)
      (fun v hv => le_sup_right (a := U) (b := W) hv)

private lemma finite_sup_finset {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Finset ι) (f : ι → Submodule K V) (hfin : ∀ i ∈ s, Module.Finite K (f i)) :
    Module.Finite K (s.sup f : Submodule K V) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    infer_instance
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    have : Module.Finite K (f a) := hfin a (Finset.mem_insert_self a s)
    have : Module.Finite K (s.sup f : Submodule K V) :=
      ih fun i hi => hfin i (Finset.mem_insert_of_mem hi)
    let φ : (f a) × (s.sup f : Submodule K V) →ₗ[K] V :=
      (f a).subtype.coprod (s.sup f).subtype
    have hrange : LinearMap.range φ = f a ⊔ s.sup f := by
      ext x
      simp only [LinearMap.mem_range, Submodule.mem_sup, Prod.exists, φ,
        LinearMap.coprod_apply, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨u, hu⟩, ⟨w, hw⟩, rfl⟩
        exact ⟨u, hu, w, hw, rfl⟩
      · rintro ⟨u, hu, w, hw, rfl⟩
        exact ⟨⟨u, hu⟩, ⟨w, hw⟩, rfl⟩
    rw [← hrange]
    exact Module.Finite.range φ

private lemma exists_sum_of_mem_finset_sup {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [DecidableEq ι] (s : Finset ι) (f : ι → Submodule K V) :
    ∀ v ∈ s.sup f, ∃ g : ι → V, (∀ i ∈ s, g i ∈ f i) ∧ ∑ i ∈ s, g i = v := by
  induction s using Finset.induction_on with
  | empty =>
    intro v hv
    rw [Finset.sup_empty] at hv
    have hv0 : v = 0 := hv
    exact ⟨0, fun _ hi => (Finset.notMem_empty _ hi).elim, by simp [hv0]⟩
  | insert a s ha ih =>
    intro v hv
    rw [Finset.sup_insert] at hv
    rcases Submodule.mem_sup.mp hv with ⟨x, hx, y, hy, rfl⟩
    rcases ih y hy with ⟨g, hg, hsum⟩
    refine ⟨fun i => if i = a then x else g i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp [hx]
      · have hne : i ≠ a := fun hEq => ha (hEq ▸ his)
        simp [hne, hg i his]
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      congr 1
      rw [← hsum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun hEq => ha (hEq ▸ hi)
      simp [hne]

private lemma weight_lieSpan_lift {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
    [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
    (h : LieSubalgebra K l) (gI : LieIdeal K l)
    (hlevi : h.toSubmodule ⊔ gI.toSubmodule = ⊤)
    (lam : h → K) (v : M) (hv : v ∈ weightSpace h M lam) :
    ∃ N : LieSubmodule K l M,
      v ∈ N ∧
      N.toSubmodule = (LieSubmodule.lieSpan K gI.toLieSubalgebra ({v} : Set M)).toSubmodule := by
  let S : LieSubmodule K gI.toLieSubalgebra M :=
    LieSubmodule.lieSpan K gI.toLieSubalgebra ({v} : Set M)
  let Sinv : LieSubmodule K gI.toLieSubalgebra M :=
    { carrier := {w : M | w ∈ S ∧ ∀ x : h, ⁅(x : l), w⁆ ∈ S}
      add_mem' := fun {u w} hu hw =>
        ⟨S.add_mem hu.1 hw.1, fun x => by rw [lie_add]; exact S.add_mem (hu.2 x) (hw.2 x)⟩
      zero_mem' := ⟨S.zero_mem, fun x => by rw [lie_zero]; exact S.zero_mem⟩
      smul_mem' := fun c {w} hw =>
        ⟨S.smul_mem c hw.1, fun x => by rw [lie_smul]; exact S.smul_mem c (hw.2 x)⟩
      lie_mem := fun {y w} hw => by
        refine ⟨S.lie_mem hw.1, fun x => ?_⟩
        change ⁅(x : l), ⁅(y : l), w⁆⁆ ∈ S
        rw [leibniz_lie]
        have hxy : ⁅(x : l), (y : l)⁆ ∈ gI := gI.lie_mem y.2
        have h1 : ⁅(⟨⁅(x : l), (y : l)⁆, hxy⟩ : gI.toLieSubalgebra), w⁆ ∈ S := S.lie_mem hw.1
        have h2 : ⁅y, ⁅(x : l), w⁆⁆ ∈ S := S.lie_mem (hw.2 x)
        exact S.add_mem h1 h2 }
  have hvS : v ∈ S := LieSubmodule.subset_lieSpan (Set.mem_singleton v)
  have hle : S ≤ Sinv := by
    rw [LieSubmodule.lieSpan_le]
    rintro w rfl
    refine ⟨hvS, fun x => ?_⟩
    rw [hv x]
    exact S.smul_mem (lam x) hvS
  have hinv : ∀ w ∈ S, ∀ x : h, ⁅(x : l), w⁆ ∈ S := fun w hw => (hle hw).2
  let N : LieSubmodule K l M :=
    { S.toSubmodule with
      lie_mem := fun {z w} hw => by
        have hz : z ∈ h.toSubmodule ⊔ gI.toSubmodule := by rw [hlevi]; trivial
        rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
        rw [add_lie]
        have h1 : ⁅x, w⁆ ∈ S := hinv w hw ⟨x, hx⟩
        have h2 : ⁅(⟨y, hy⟩ : gI.toLieSubalgebra), w⁆ ∈ S := S.lie_mem hw
        exact S.add_mem h1 h2 }
  exact ⟨N, hvS, rfl⟩

private lemma weight_sum_mem_of_h_inv {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
    [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
    (h : LieSubalgebra K l) (N : Submodule K M)
    (hN : ∀ x : h, ∀ w ∈ N, ⁅(x : l), w⁆ ∈ N) :
    ∀ n : ℕ, ∀ (s : Finset (h → K)), s.card = n →
      ∀ (f : (h → K) → M), (∀ μ ∈ s, f μ ∈ weightSpace h M μ) →
        (∑ μ ∈ s, f μ) ∈ N → ∀ μ ∈ s, f μ ∈ N := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hcard f hf hsum μ hμ
    classical
    by_cases h1 : s.card ≤ 1
    · have hsub := Finset.card_le_one.mp h1
      have hs : s = {μ} := Finset.Subset.antisymm
        (fun ν hν => Finset.mem_singleton.mpr (hsub ν hν μ hμ))
        (Finset.singleton_subset_iff.mpr hμ)
      rw [hs, Finset.sum_singleton] at hsum
      exact hsum
    · have hgt : 1 < s.card := Nat.lt_of_not_ge h1
      rcases Finset.exists_mem_ne hgt μ with ⟨ν, hνs, hνne⟩
      have hne_fn : ∃ x : h, ν x ≠ μ x := Function.ne_iff.mp hνne
      rcases hne_fn with ⟨x, hx⟩
      have hw' : ⁅(x : l), ∑ τ ∈ s, f τ⁆ - ν x • (∑ τ ∈ s, f τ) ∈ N :=
        N.sub_mem (hN x _ hsum) (N.smul_mem (ν x) hsum)
      have hcalc : ⁅(x : l), ∑ τ ∈ s, f τ⁆ - ν x • (∑ τ ∈ s, f τ) =
          ∑ τ ∈ s.erase ν, (τ x - ν x) • f τ := by
        rw [lie_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        rw [← Finset.add_sum_erase s _ hνs]
        have hzero : ⁅(x : l), f ν⁆ - ν x • f ν = 0 := by
          rw [hf ν hνs x, sub_self]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [hf τ (Finset.mem_of_mem_erase hτ) x, ← sub_smul]
      rw [hcalc] at hw'
      have hcard' : (s.erase ν).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hνs
      have hmem' : (μ x - ν x) • f μ ∈ N :=
        ih (s.erase ν).card hcard' (s.erase ν) rfl
          (fun τ => (τ x - ν x) • f τ)
          (fun τ hτ => (weightSpace h M τ).smul_mem _ (hf τ (Finset.mem_of_mem_erase hτ)))
          hw' μ (Finset.mem_erase.mpr ⟨hνne.symm, hμ⟩)
      have hsub_ne : μ x - ν x ≠ 0 := sub_ne_zero.mpr hx.symm
      have hfinal := N.smul_mem (μ x - ν x)⁻¹ hmem'
      rwa [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul] at hfinal

private lemma exists_finset_weight_sum {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
    [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
    (h : LieSubalgebra K l) (v : M) (hv : v ∈ ⨆ μ : h → K, weightSpace h M μ) :
    ∃ (s : Finset (h → K)) (f : (h → K) → M),
      (∀ μ ∈ s, f μ ∈ weightSpace h M μ) ∧ ∑ μ ∈ s, f μ = v := by
  classical
  rcases Submodule.mem_iSup_iff_exists_finset.mp hv with ⟨s, hs⟩
  rw [← Finset.sup_eq_iSup] at hs
  rcases exists_sum_of_mem_finset_sup s (weightSpace h M) v hs with ⟨f, hf, hsum⟩
  exact ⟨s, f, hf, hsum⟩

private lemma weightSpace_iSupIndep {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
    [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
    (h : LieSubalgebra K l) :
    iSupIndep (weightSpace h M) := by
  classical
  rw [iSupIndep_def]
  intro μ
  rw [disjoint_iff]
  apply eq_bot_iff.mpr
  intro v hv
  rcases hv with ⟨hvμ, hvrest⟩
  rcases Submodule.mem_iSup_iff_exists_finset.mp hvrest with ⟨s, hs⟩
  let s0 : Finset (h → K) := s.erase μ
  have hv_s0 : v ∈ s0.sup (weightSpace h M) := by
    rw [Finset.sup_eq_iSup]
    have hle : (⨆ ν ∈ s, ⨆ (_ : ν ≠ μ), weightSpace h M ν) ≤
        ⨆ ν ∈ s0, weightSpace h M ν := by
      refine iSup₂_le fun ν hνs => iSup_le fun hνne => ?_
      exact le_iSup₂ (f := fun τ (_ : τ ∈ s0) => weightSpace h M τ)
        ν (Finset.mem_erase.mpr ⟨hνne, hνs⟩)
    exact hle hs
  rcases exists_sum_of_mem_finset_sup s0 (weightSpace h M) v hv_s0 with ⟨g, hg, hsum_g⟩
  have hμ_notin : μ ∉ s0 := Finset.notMem_erase μ s
  let f : (h → K) → M := fun τ => if τ = μ then -v else g τ
  have hf : ∀ τ ∈ insert μ s0, f τ ∈ weightSpace h M τ := by
    intro τ hτ
    rcases Finset.mem_insert.mp hτ with rfl | hτs0
    · simp only [f, ↓reduceIte]
      exact (weightSpace h M τ).neg_mem hvμ
    · have hne : τ ≠ μ := fun hEq => hμ_notin (hEq ▸ hτs0)
      simp only [f, hne, ↓reduceIte]
      exact hg τ hτs0
  have hsum : ∑ τ ∈ insert μ s0, f τ = 0 := by
    rw [Finset.sum_insert hμ_notin]
    simp only [f, ↓reduceIte]
    have hs0_eq : ∑ τ ∈ s0, (if τ = μ then -v else g τ) = v := by
      rw [← hsum_g]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      have hne : τ ≠ μ := fun hEq => hμ_notin (hEq ▸ hτ)
      simp [hne]
    rw [hs0_eq, neg_add_cancel]
  have hbot_inv : ∀ x : h, ∀ w ∈ (⊥ : Submodule K M), ⁅(x : l), w⁆ ∈ (⊥ : Submodule K M) := by
    intro x w hw
    have hw0 : w = 0 := hw
    subst hw0
    simp
  have hmem := weight_sum_mem_of_h_inv h ⊥ hbot_inv (insert μ s0).card (insert μ s0) rfl f hf
    (by rw [hsum]; exact zero_mem _) μ (Finset.mem_insert_self μ s0)
  have hneg0 : -v = 0 := by
    have : f μ = 0 := hmem
    simpa [f] using this
  exact neg_eq_zero.mp hneg0

private lemma h_invariant_weight_decomp {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
    [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
    (h : LieSubalgebra K l)
    (hspan : (⨆ μ : h → K, weightSpace h M μ) = ⊤)
    (N : Submodule K M) (hN : ∀ x : h, ∀ w ∈ N, ⁅(x : l), w⁆ ∈ N) :
    N = ⨆ μ : h → K, N ⊓ weightSpace h M μ := by
  apply le_antisymm
  · intro w hw
    have hw_top : w ∈ ⨆ μ : h → K, weightSpace h M μ := by rw [hspan]; trivial
    rcases exists_finset_weight_sum h w hw_top with ⟨s, f, hf, hsum⟩
    have hmemN : ∀ μ ∈ s, f μ ∈ N :=
      weight_sum_mem_of_h_inv h N hN s.card s rfl f hf (by rwa [hsum])
    rw [← hsum]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    exact le_iSup (fun τ => N ⊓ weightSpace h M τ) μ ⟨hmemN μ hμ, hf μ hμ⟩
  · exact iSup_le fun _ => inf_le_left

private lemma local_finite_levi {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
    [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
    (h : LieSubalgebra K l) (gI : LieIdeal K l)
    (hlevi : h.toSubmodule ⊔ gI.toSubmodule = ⊤)
    (hspan : (⨆ μ : h → K, weightSpace h M μ) = ⊤)
    (hloc : ∀ (μ : h → K) (v : M), v ∈ weightSpace h M μ →
      Module.Finite K (LieSubmodule.lieSpan K gI.toLieSubalgebra ({v} : Set M)))
    (u : M) :
    ∃ N' : LieSubmodule K l M, Module.Finite K N' ∧ u ∈ N' := by
  classical
  have hu_top : u ∈ ⨆ μ : h → K, weightSpace h M μ := by rw [hspan]; trivial
  rcases exists_finset_weight_sum h u hu_top with ⟨s, f, hf, hsum⟩
  have hex : ∀ μ : h → K, ∃ N : LieSubmodule K l M,
      (μ ∈ s → f μ ∈ N ∧ Module.Finite K N) := by
    intro μ
    by_cases hμ : μ ∈ s
    · rcases weight_lieSpan_lift h gI hlevi μ (f μ) (hf μ hμ) with ⟨N, hfN, hNeq⟩
      have : Module.Finite K (LieSubmodule.lieSpan K gI.toLieSubalgebra ({f μ} : Set M)) :=
        hloc μ (f μ) (hf μ hμ)
      have hfinN : Module.Finite K N :=
        Module.Finite.equiv (LinearEquiv.ofEq _ _ hNeq.symm)
      exact ⟨N, fun _ => ⟨hfN, hfinN⟩⟩
    · exact ⟨⊥, fun hc => (hμ hc).elim⟩
  choose N hN using hex
  let N' : LieSubmodule K l M := s.sup N
  let fSub : (h → K) → Submodule K M := fun μ => (N μ).toSubmodule
  have hN'_toSub : N'.toSubmodule = s.sup fSub := by
    simp only [N', fSub, Finset.sup_eq_iSup, toSubmodule_iSup_eq]
  have hfinN' : Module.Finite K N' := by
    have : Module.Finite K (s.sup fSub : Submodule K M) :=
      finite_sup_finset s fSub fun μ hμ => (hN μ hμ).2
    exact Module.Finite.equiv (LinearEquiv.ofEq _ _ hN'_toSub.symm)
  have huN' : u ∈ N' := by
    rw [← hsum]
    refine N'.toSubmodule.sum_mem fun μ hμ => ?_
    exact Finset.le_sup (f := N) hμ (hN μ hμ).1
  exact ⟨N', hfinN', huN'⟩

private lemma finite_cr_le_iSup_simple {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
    [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
    (hcr : ∀ N : LieSubmodule K l M, Module.Finite K N →
      ∀ U : LieSubmodule K l M, U ≤ N →
        ∃ W : LieSubmodule K l M, W ≤ N ∧ U ⊓ W = ⊥ ∧ U ⊔ W = N) :
    ∀ n : ℕ, ∀ N : LieSubmodule K l M, Module.Finite K N →
      Module.finrank K N = n →
      N ≤ ⨆ S ∈ ({S : LieSubmodule K l M | IsAtom S ∧ Module.Finite K S} : Set _), S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro N hfinN hrank
    by_cases hbot : N = ⊥
    · subst hbot
      exact bot_le
    · by_cases hatom : ∀ U : LieSubmodule K l M, U < N → U = ⊥
      · have hS : N ∈ ({S : LieSubmodule K l M | IsAtom S ∧ Module.Finite K S} : Set _) :=
          ⟨⟨hbot, hatom⟩, hfinN⟩
        exact le_iSup₂ (f := fun S (_ : S ∈ {S : LieSubmodule K l M | IsAtom S ∧ Module.Finite K S}) => S)
          N hS
      · push Not at hatom
        rcases hatom with ⟨U, hUlt, hUne⟩
        rcases hcr N hfinN U hUlt.le with ⟨W, hWle, hUWbot, hUWsup⟩
        have hWne : W ≠ ⊥ := by
          intro hW0
          rw [hW0, sup_bot_eq] at hUWsup
          exact hUlt.ne hUWsup
        have hWlt : W < N := by
          refine lt_of_le_of_ne hWle ?_
          intro hWeq
          rw [hWeq, inf_eq_left.mpr hUlt.le] at hUWbot
          exact hUne hUWbot
        have hfinU : Module.Finite K U := by
          have hle : U.toSubmodule ≤ N.toSubmodule := hUlt.le
          let emb : U →ₗ[K] N := Submodule.inclusion hle
          have hinj : Function.Injective emb := Submodule.inclusion_injective hle
          exact Module.Finite.of_injective emb hinj
        have hfinW : Module.Finite K W := by
          have hle : W.toSubmodule ≤ N.toSubmodule := hWlt.le
          let emb : W →ₗ[K] N := Submodule.inclusion hle
          have hinj : Function.Injective emb := Submodule.inclusion_injective hle
          exact Module.Finite.of_injective emb hinj
        have hUsublt : U.toSubmodule < N.toSubmodule :=
          lt_of_le_of_ne hUlt.le fun hEq => hUlt.ne (SetLike.ext fun v => by
            change v ∈ U.toSubmodule ↔ v ∈ N.toSubmodule; rw [hEq])
        have hWsublt : W.toSubmodule < N.toSubmodule :=
          lt_of_le_of_ne hWlt.le fun hEq => hWlt.ne (SetLike.ext fun v => by
            change v ∈ W.toSubmodule ↔ v ∈ N.toSubmodule; rw [hEq])
        have hUrank : Module.finrank K U < n := by
          rw [← hrank]
          exact Submodule.finrank_lt_finrank_of_lt hUsublt
        have hWrank : Module.finrank K W < n := by
          rw [← hrank]
          exact Submodule.finrank_lt_finrank_of_lt hWsublt
        rw [← hUWsup]
        exact sup_le (ih _ hUrank U hfinU rfl) (ih _ hWrank W hfinW rfl)

private lemma chain_finset_subset {α : Type*} {C : Set (Set α)} (hC : IsChain (· ⊆ ·) C) :
    ∀ (F : Finset α), (∀ a ∈ F, a ∈ ⋃₀ C) → F.Nonempty → ∃ T ∈ C, ∀ a ∈ F, a ∈ T := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _ hne
    exact (Finset.not_nonempty_empty hne).elim
  | insert a s ha ih =>
    intro hmem _
    rcases Set.mem_sUnion.mp (hmem a (Finset.mem_insert_self a s)) with ⟨Ta, hTaC, haTa⟩
    by_cases hs : s.Nonempty
    · rcases ih (fun b hb => hmem b (Finset.mem_insert_of_mem hb)) hs with ⟨Ts, hTsC, hsTs⟩
      rcases hC.total hTaC hTsC with hsub | hsub
      · refine ⟨Ts, hTsC, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact hsub haTa
        · exact hsTs b hbs
      · refine ⟨Ta, hTaC, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact haTa
        · exact hsub (hsTs b hbs)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨Ta, hTaC, fun b hb => by rw [Finset.mem_singleton.mp hb]; exact haTa⟩

private lemma direct_sum_simple_of_local_finite_cr {K l M : Type*} [Field K] [LieRing l]
    [LieAlgebra K l] [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
    (hloc : ∀ u : M, ∃ N' : LieSubmodule K l M, Module.Finite K N' ∧ u ∈ N')
    (hcr : ∀ N : LieSubmodule K l M, Module.Finite K N →
      ∀ U : LieSubmodule K l M, U ≤ N →
        ∃ W : LieSubmodule K l M, W ≤ N ∧ U ⊓ W = ⊥ ∧ U ⊔ W = N) :
    ∃ T : Set (LieSubmodule K l M),
      (∀ S ∈ T, IsAtom S ∧ Module.Finite K S) ∧
      iSupIndep (fun S : T => (S : LieSubmodule K l M)) ∧
      (⨆ S : T, (S : LieSubmodule K l M)) = ⊤ := by
  classical
  let 𝒮 : Set (LieSubmodule K l M) := {S | IsAtom S ∧ Module.Finite K S}
  have h𝒮_top : (⨆ S ∈ 𝒮, S) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    rcases hloc u with ⟨N', hfinN', huN'⟩
    exact finite_cr_le_iSup_simple hcr (Module.finrank K N') N' hfinN' rfl huN'
  let Indep : Set (Set (LieSubmodule K l M)) :=
    {T | T ⊆ 𝒮 ∧ iSupIndep (fun S : T => (S : LieSubmodule K l M))}
  have hzorn : ∀ C ⊆ Indep, IsChain (· ⊆ ·) C → ∃ ub ∈ Indep, ∀ T ∈ C, T ⊆ ub := by
    intro C hCsub hCchain
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun T hTC => Set.subset_sUnion_of_mem hTC⟩
    · intro S hS
      rcases Set.mem_sUnion.mp hS with ⟨T, hTC, hST⟩
      exact (hCsub hTC).1 hST
    · rw [iSupIndep_def]
      intro S
      rw [disjoint_iff]
      apply eq_bot_iff.mpr
      intro v hv
      rcases hv with ⟨hvS, hvrest⟩
      have hvrest_sub : v ∈ (⨆ (R : ⋃₀ C) (_ : R ≠ S), (R : LieSubmodule K l M)).toSubmodule :=
        hvrest
      rw [toSubmodule_iSup_eq] at hvrest_sub
      simp_rw [toSubmodule_iSup_eq] at hvrest_sub
      rcases Submodule.mem_iSup_iff_exists_finset.mp hvrest_sub with ⟨F, hF⟩
      let F' : Finset (LieSubmodule K l M) := insert S.1 (F.image Subtype.val)
      have hF'mem : ∀ R ∈ F', R ∈ ⋃₀ C := by
        intro R hR
        rcases Finset.mem_insert.mp hR with rfl | hRimg
        · exact S.2
        · rcases Finset.mem_image.mp hRimg with ⟨R', _, rfl⟩
          exact R'.2
      rcases chain_finset_subset hCchain F' hF'mem (Finset.insert_nonempty _ _) with
        ⟨T0, hT0C, hF'T0⟩
      have hST0 : S.1 ∈ T0 := hF'T0 S.1 (Finset.mem_insert_self _ _)
      have hv_in_T0 : v ∈ (⨆ (R : T0) (_ : R ≠ ⟨S.1, hST0⟩), (R : LieSubmodule K l M)).toSubmodule := by
        rw [toSubmodule_iSup_eq]
        simp_rw [toSubmodule_iSup_eq]
        have hle : (⨆ R ∈ F, ⨆ (_ : R ≠ S), (R : LieSubmodule K l M).toSubmodule) ≤
            ⨆ (R : T0) (_ : R ≠ ⟨S.1, hST0⟩), (R : LieSubmodule K l M).toSubmodule := by
          refine iSup₂_le fun R hRF => iSup_le fun hRne => ?_
          have hRT0 : R.1 ∈ T0 :=
            hF'T0 R.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hRF))
          have hne' : (⟨R.1, hRT0⟩ : T0) ≠ ⟨S.1, hST0⟩ := fun hEq =>
            hRne (Subtype.ext (congrArg (Subtype.val : T0 → LieSubmodule K l M) hEq))
          exact le_iSup₂ (f := fun (R : T0) (_ : R ≠ ⟨S.1, hST0⟩) =>
            (R : LieSubmodule K l M).toSubmodule) ⟨R.1, hRT0⟩ hne'
        exact hle hF
      have hdisjT0 : Disjoint (S.1)
          (⨆ (R : T0) (_ : R ≠ ⟨S.1, hST0⟩), (R : LieSubmodule K l M)) :=
        iSupIndep_def.mp (hCsub hT0C).2 ⟨S.1, hST0⟩
      have hbot : v ∈ S.1 ⊓ (⨆ (R : T0) (_ : R ≠ ⟨S.1, hST0⟩), (R : LieSubmodule K l M)) :=
        ⟨hvS, hv_in_T0⟩
      rw [disjoint_iff.mp hdisjT0] at hbot
      exact hbot
  rcases zorn_subset Indep hzorn with ⟨T, hTmax⟩
  have hTindep : T ∈ Indep := hTmax.prop
  refine ⟨T, hTindep.1, hTindep.2, ?_⟩
  rw [← h𝒮_top]
  apply le_antisymm
  · refine iSup_le fun S => ?_
    exact le_iSup₂ (f := fun R (_ : R ∈ 𝒮) => R) S.1 (hTindep.1 S.2)
  · refine iSup₂_le fun S hS => ?_
    let M0 : LieSubmodule K l M := ⨆ R : T, (R : LieSubmodule K l M)
    have hAtom : IsAtom S := hS.1
    by_cases hle : S ≤ M0
    · exact hle
    · exfalso
      have hlt : S ⊓ M0 < S := lt_of_le_of_ne inf_le_left fun hEq =>
        hle (hEq ▸ inf_le_right)
      have hdisj : Disjoint S M0 := disjoint_iff.mpr (hAtom.2 _ hlt)
      have hSnotin : S ∉ T := fun hST => by
        have hle' : S ≤ M0 := le_iSup (fun R : T => (R : LieSubmodule K l M)) ⟨S, hST⟩
        exact hle hle'
      let T' : Set (LieSubmodule K l M) := insert S T
      have hins : T' ∈ Indep := by
        refine ⟨Set.insert_subset hS hTindep.1, ?_⟩
        rw [iSupIndep_def]
        intro R
        rw [disjoint_iff]
        apply eq_bot_iff.mpr
        intro v hv
        rcases hv with ⟨hvR, hvrest⟩
        by_cases hRS : R.1 = S
        · have hvM0 : v ∈ M0 := by
            have hle' : (⨆ (R' : T') (_ : R' ≠ R), (R' : LieSubmodule K l M)) ≤ M0 := by
              refine iSup₂_le fun R' hR'ne => ?_
              have hR'T : R'.1 ∈ T := by
                rcases Set.mem_insert_iff.mp R'.2 with hEq | hT'
                · exact (hR'ne (Subtype.ext (hEq.trans hRS.symm))).elim
                · exact hT'
              exact le_iSup (fun Q : T => (Q : LieSubmodule K l M)) ⟨R'.1, hR'T⟩
            exact hle' hvrest
          have hbot : v ∈ S ⊓ M0 := ⟨hRS ▸ hvR, hvM0⟩
          rw [disjoint_iff.mp hdisj] at hbot
          exact hbot
        · have hRT : R.1 ∈ T := (Set.mem_insert_iff.mp R.2).resolve_left hRS
          let restT : LieSubmodule K l M :=
            ⨆ (Q : T) (_ : Q ≠ ⟨R.1, hRT⟩), (Q : LieSubmodule K l M)
          have hle_sup : (⨆ (R' : T') (_ : R' ≠ R), (R' : LieSubmodule K l M)) ≤
              S ⊔ restT := by
            refine iSup₂_le fun R' hR'ne => ?_
            rcases Set.mem_insert_iff.mp R'.2 with hEq | hT'
            · rw [hEq]
              exact le_sup_left
            · have hneT : (⟨R'.1, hT'⟩ : T) ≠ ⟨R.1, hRT⟩ := fun hEq =>
                hR'ne (Subtype.ext (congrArg (Subtype.val : T → LieSubmodule K l M) hEq))
              exact le_sup_of_le_right
                (le_iSup₂ (f := fun (Q : T) (_ : Q ≠ ⟨R.1, hRT⟩) =>
                  (Q : LieSubmodule K l M)) ⟨R'.1, hT'⟩ hneT)
          have hvsup : v ∈ S.toSubmodule ⊔ restT.toSubmodule := by
            rw [← toSubmodule_sup_eq]
            exact hle_sup hvrest
          rcases Submodule.mem_sup.mp hvsup with ⟨s, hsS, w, hwrest, hsw⟩
          have hs_in_M0 : s ∈ M0 := by
            have hvM0 : v ∈ M0 := le_iSup (fun Q : T => (Q : LieSubmodule K l M)) ⟨R.1, hRT⟩ hvR
            have hwM0 : w ∈ M0 := by
              have hleM0 : restT ≤ M0 := iSup₂_le fun Q _ =>
                le_iSup (fun Q' : T => (Q' : LieSubmodule K l M)) Q
              exact hleM0 hwrest
            have hs_eq : s = v - w := eq_sub_of_add_eq hsw
            rw [hs_eq]
            exact M0.sub_mem hvM0 hwM0
          have hs0 : s = 0 := by
            have hbot : s ∈ S ⊓ M0 := ⟨hsS, hs_in_M0⟩
            rw [disjoint_iff.mp hdisj] at hbot
            exact hbot
          have hvw : v = w := by rw [← hsw, hs0, zero_add]
          have hdisjR : Disjoint R.1 restT := iSupIndep_def.mp hTindep.2 ⟨R.1, hRT⟩
          have hbot : v ∈ R.1 ⊓ restT := ⟨hvR, hvw ▸ hwrest⟩
          rw [disjoint_iff.mp hdisjR] at hbot
          exact hbot
      have hEq : T' = T := (hTmax.eq_of_subset hins (Set.subset_insert S T)).symm
      exact hSnotin (hEq ▸ Set.mem_insert S T)

private lemma concrete_sl3_levi :
    cartanLevi.toSubmodule ⊔ sl2IdealLevi.toSubmodule = ⊤ ∧
      sl2IdealLevi ≠ ⊤ ∧ cartanLevi ≠ ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro X _
    let c : ℚ := X.1.1 2 2
    let Dm : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![-c / 2, -c / 2, c]
    have hDtr : Matrix.trace Dm = 0 := by
      simp only [Dm, Matrix.trace_diagonal, Fin.sum_univ_three]
      change (-c / 2) + (-c / 2) + c = 0
      ring
    let Dsl : sl3Q := ⟨Dm, hDtr⟩
    have hDlevi : Dsl ∈ leviSL3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [Dsl, Dm]
    let D : leviSL3 := ⟨Dsl, hDlevi⟩
    have hDcart : D ∈ cartanLevi := by
      refine ⟨?_, ?_⟩ <;>
        simp [D, Dsl, Dm]
    have hXD : X - D ∈ sl2IdealLevi := by
      change (X.1.1 - D.1.1) 2 2 = 0
      simp [D, Dsl, Dm, c]
    have hsum : D + (X - D) = X := add_sub_cancel D X
    rw [← hsum]
    exact Submodule.add_mem_sup hDcart hXD
  · intro htop
    let Dm : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![-1 / 2, -1 / 2, 1]
    have hDtr : Matrix.trace Dm = 0 := by
      simp only [Dm, Matrix.trace_diagonal, Fin.sum_univ_three]
      change (-1 / 2 : ℚ) + (-1 / 2 : ℚ) + 1 = 0
      ring
    let D : leviSL3 := ⟨⟨Dm, hDtr⟩, by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Dm]⟩
    have hmem : D ∈ sl2IdealLevi := by rw [htop]; trivial
    have h22 : D.1.1 2 2 = 0 := hmem
    simp [D, Dm] at h22
  · intro htop
    let Em : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    have hEtr : Matrix.trace Em = 0 := by
      simp [Em, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    let E : leviSL3 := ⟨⟨Em, hEtr⟩, by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Em]⟩
    have hmem : E ∈ cartanLevi := by rw [htop]; trivial
    have h01 : E.1.1 0 1 = 0 := hmem.1
    simp [E, Em] at h01

end OMA.P_mo_372584

theorem OMA.solution : type_of% @OMA.S_mo_372584.main := by
  refine ⟨?_, ?_, OMA.P_mo_372584.concrete_sl3_levi⟩
  · intro K l M _ _ _ _ _ _ _ h gI hlevi
    exact ⟨fun lam v hv => OMA.P_mo_372584.weight_lieSpan_lift h gI hlevi lam v hv,
      fun hspan => ⟨OMA.P_mo_372584.weightSpace_iSupIndep h,
        fun N hN => OMA.P_mo_372584.h_invariant_weight_decomp h hspan N hN⟩,
      fun hspan hloc u => OMA.P_mo_372584.local_finite_levi h gI hlevi hspan hloc u⟩
  · intro K l M _ _ _ _ _ _ _ hloc hcr
    exact OMA.P_mo_372584.direct_sum_simple_of_local_finite_cr hloc hcr
