import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2

-- Step SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R1.H2.R2.H1
-- Credit: @MatEE404
-- Reduced product: take the product of the given modules over all finite collections of
-- systems of parameters and divide by the sequences vanishing on a cofinal set of collections.
-- A witness outside m times each factor survives; weak regularity holds on the cofinal set of
-- collections containing a given system, and finitely generated ideal multiples commute with
-- products and with the quotient map.

namespace OMA.SmallCMReducedProduct

open IsLocalRing Module

section Generic

variable {R : Type} [CommRing R] {ι : Type} (W : ι → Type) [∀ F, AddCommGroup (W F)]
  [∀ F, Module R (W F)]

theorem pi_mem (l : List R) (x : ∀ F, W F)
    (hx : ∀ F, x F ∈ Ideal.ofList l • (⊤ : Submodule R (W F))) :
    x ∈ Ideal.ofList l • (⊤ : Submodule R (∀ F, W F)) := by
  induction l generalizing x with
  | nil =>
    have hx0 : x = 0 := by
      funext F
      have h := hx F
      rw [Ideal.ofList_nil, Submodule.bot_smul] at h
      exact (Submodule.mem_bot R).mp h
    rw [hx0]
    exact zero_mem _
  | cons a l ih =>
    have h : ∀ F, ∃ y : W F, ∃ z : W F,
        z ∈ Ideal.ofList l • (⊤ : Submodule R (W F)) ∧ a • y + z = x F := by
      intro F
      have h1 := hx F
      rw [Ideal.ofList_cons_smul, Submodule.mem_sup] at h1
      obtain ⟨u, hu, z, hz, huz⟩ := h1
      obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
      exact ⟨y, z, hz, huz⟩
    choose y z hz hyz using h
    have hx' : x = a • y + z := by
      funext F
      exact (hyz F).symm
    rw [hx', Ideal.ofList_cons_smul]
    exact Submodule.add_mem_sup
      ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, trivial, rfl⟩) (ih z hz)

theorem proj_mem (I : Ideal R) (F : ι) (y : ∀ F, W F)
    (hy : y ∈ I • (⊤ : Submodule R (∀ F, W F))) : y F ∈ I • (⊤ : Submodule R (W F)) := by
  have h : (I • (⊤ : Submodule R (∀ F, W F))).map (LinearMap.proj F) ≤
      I • (⊤ : Submodule R (W F)) := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact h ⟨y, hy, rfl⟩

variable (R) [SemilatticeSup ι] [Nonempty ι]

/-- Sequences vanishing from some index on. -/
def Null : Submodule R (∀ F, W F) where
  carrier := {f | ∃ G : ι, ∀ F, G ≤ F → f F = 0}
  add_mem' := by
    rintro f g ⟨G1, h1⟩ ⟨G2, h2⟩
    refine ⟨G1 ⊔ G2, fun F hF ↦ ?_⟩
    rw [Pi.add_apply, h1 F (le_sup_left.trans hF), h2 F (le_sup_right.trans hF), add_zero]
  zero_mem' := by
    obtain ⟨G⟩ := ‹Nonempty ι›
    exact ⟨G, fun _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c f ⟨G, h⟩
    refine ⟨G, fun F hF ↦ ?_⟩
    rw [Pi.smul_apply, h F hF, smul_zero]

variable {R W}

theorem map_mkQ (I : Ideal R) :
    (I • (⊤ : Submodule R (∀ F, W F))).map (Null R W).mkQ = I • ⊤ := by
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]

theorem lift_mem (I : Ideal R) (p : ∀ F, W F)
    (hp : (Null R W).mkQ p ∈ I • (⊤ : Submodule R ((∀ F, W F) ⧸ Null R W))) :
    ∃ y ∈ I • (⊤ : Submodule R (∀ F, W F)), ∃ G : ι, ∀ F, G ≤ F → p F = y F := by
  rw [← map_mkQ I] at hp
  obtain ⟨y, hy, hyp⟩ := hp
  have h2 : y - p ∈ Null R W := (Submodule.Quotient.eq (Null R W)).mp hyp
  obtain ⟨G, hG⟩ : ∃ G : ι, ∀ F, G ≤ F → (y - p) F = 0 := h2
  refine ⟨y, hy, G, fun F hF ↦ ?_⟩
  have h3 := hG F hF
  rw [Pi.sub_apply, sub_eq_zero] at h3
  exact h3.symm

end Generic

end OMA.SmallCMReducedProduct

open OMA.SmallCMReducedProduct IsLocalRing Module in
theorem OMA.SmallCMReducedProduct.main_aux : OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2.H1 := by
  intro R _ _ h
  classical
  choose W hAG hMod hprop using h
  letI inst1 : ∀ F, AddCommGroup (W F) := hAG
  letI inst2 : ∀ F, Module R (W F) := hMod
  have hw : ∀ F, ∃ w : W F, w ∉ maximalIdeal R • (⊤ : Submodule R (W F)) := by
    intro F
    by_contra hc
    push_neg at hc
    exact (hprop F).1 (eq_top_iff.mpr fun x _ ↦ hc x)
  choose w hw using hw
  have hne : maximalIdeal R • (⊤ : Submodule R ((∀ F, W F) ⧸ Null R W)) ≠ ⊤ := by
    intro htop
    have hmem : (Null R W).mkQ w ∈ maximalIdeal R • (⊤ : Submodule R ((∀ F, W F) ⧸ Null R W)) := by
      rw [htop]
      trivial
    obtain ⟨y, hy, G, hG⟩ := lift_mem _ w hmem
    exact hw G (by rw [hG G le_rfl]; exact proj_mem W _ G y hy)
  refine ⟨(∀ F, W F) ⧸ Null R W, inferInstance, inferInstance, ⟨hne, fun rs hs ↦ ?_⟩⟩
  refine ⟨?_, ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
    intro i
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro q hq
    obtain ⟨p, rfl⟩ := (Null R W).mkQ_surjective q
    have hq' : (Null R W).mkQ (rs[i] • p) ∈
        Ideal.ofList (rs.take i) • (⊤ : Submodule R ((∀ F, W F) ⧸ Null R W)) := by
      rw [LinearMap.map_smul]
      exact hq
    obtain ⟨y, hy, G, hG⟩ := lift_mem _ (rs[i] • p) hq'
    let s : {rs : List R // IsSystemOfParameters R rs} := ⟨rs, hs⟩
    let G' : Finset {rs : List R // IsSystemOfParameters R rs} := insert s G
    have hreg : ∀ F, G' ≤ F →
        p F ∈ Ideal.ofList (rs.take i) • (⊤ : Submodule R (W F)) := by
      intro F hF
      have hsF : s ∈ F := (Finset.le_iff_subset.mp hF) (Finset.mem_insert_self _ _)
      have hwr : RingTheory.Sequence.IsWeaklyRegular (W F) rs := (hprop F).2 s hsF
      rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin] at hwr
      have hi := hwr i
      rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hi
      apply hi
      have hGF : G ≤ F :=
        Finset.le_iff_subset.mpr ((Finset.subset_insert _ _).trans (Finset.le_iff_subset.mp hF))
      have h4 := hG F hGF
      rw [Pi.smul_apply] at h4
      rw [h4]
      exact proj_mem W _ F y hy
    let p' : ∀ F, W F := fun F ↦ if G' ≤ F then p F else 0
    have hp' : p' ∈ Ideal.ofList (rs.take i) • (⊤ : Submodule R (∀ F, W F)) := by
      apply pi_mem
      intro F
      by_cases hF : G' ≤ F
      · simp only [p', if_pos hF]
        exact hreg F hF
      · simp only [p', if_neg hF]
        exact zero_mem _
    have heq : (Null R W).mkQ p = (Null R W).mkQ p' := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine ⟨G', fun F hF ↦ ?_⟩
      simp only [Pi.sub_apply, p', if_pos hF, sub_self]
    rw [heq, ← map_mkQ]
    exact Submodule.mem_map_of_mem hp'
  · intro htop
    apply hne
    exact eq_top_iff.mpr (htop.le.trans
      (Submodule.smul_mono_left (Ideal.span_le.mpr fun r hr ↦ hs.mem_maximalIdeal hr)))

theorem OMA.solution : OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R2.H1 := by
  exact OMA.SmallCMReducedProduct.main_aux
