import OMAReductions.R_mo_510489_R1
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic

namespace OMA.R_mo_510489_R1_H1_R1

open Set Metric
open OMA.S_mo_510489 (Plane)

/-- A prescribed boundary homeomorphism extends over the closed bounded sides. -/
def H1 : Prop :=
  ∀ {C D : Set Plane}, Nonempty (sphere (0 : Plane) 1 ≃ₜ C) →
    Nonempty (sphere (0 : Plane) 1 ≃ₜ D) → ∀ e : C ≃ₜ D,
      let L (K : Set Plane) := K ∪ {x | x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)}
      ∃ F : L C ≃ₜ L D, ∀ x : C, (F ⟨x, Or.inl x.property⟩ : Plane) = (e x : Plane)

/-- Closed bounded-side extension implies extension over the closed unbounded sides. -/
def H2 : Prop :=
  (∀ {C D : Set Plane}, Nonempty (sphere (0 : Plane) 1 ≃ₜ C) →
    Nonempty (sphere (0 : Plane) 1 ≃ₜ D) → ∀ e : C ≃ₜ D,
      let L (K : Set Plane) := K ∪ {x | x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)}
      ∃ F : L C ≃ₜ L D, ∀ x : C, (F ⟨x, Or.inl x.property⟩ : Plane) = (e x : Plane)) →
  ∀ {C D : Set Plane}, Nonempty (sphere (0 : Plane) 1 ≃ₜ C) →
    Nonempty (sphere (0 : Plane) 1 ≃ₜ D) → ∀ e : C ≃ₜ D,
      let R (K : Set Plane) := K ∪ {x | x ∉ K ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x)}
      ∃ G : R C ≃ₜ R D, ∀ x : C, (G ⟨x, Or.inl x.property⟩ : Plane) = (e x : Plane)

section

private theorem isOpen_component_union {K : Set Plane} (hK : IsClosed K)
    (p : Set Plane → Prop) : IsOpen {x | x ∉ K ∧ p (connectedComponentIn Kᶜ x)} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨hx, hp⟩
  refine ⟨connectedComponentIn Kᶜ x, ?_, hK.isOpen_compl.connectedComponentIn,
    mem_connectedComponentIn hx⟩
  intro y hy
  exact ⟨connectedComponentIn_subset _ _ hy, (connectedComponentIn_eq hy).symm ▸ hp⟩

private theorem continuous_of_closed_cover {A B : Set Plane} {f : Plane → Plane}
    (hA : IsClosed A) (hB : IsClosed B) (hc : A ∪ B = univ)
    (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : Continuous f := by
  rw [← continuousOn_univ, ← hc]
  exact hfA.union_of_isClosed hfB hA hB

private theorem glue_closed_cover {A B A' B' : Set Plane}
    (hA : IsClosed A) (hB : IsClosed B) (hA' : IsClosed A') (hB' : IsClosed B')
    (hcov : A ∪ B = univ) (hcov' : A' ∪ B' = univ)
    (F : A ≃ₜ A') (G : B ≃ₜ B')
    (hF : ∀ x (hx : x ∈ A) (hy : x ∈ B), (F ⟨x, hx⟩ : Plane) = (G ⟨x, hy⟩ : Plane))
    (hG : ∀ y (hy : y ∈ A') (hx : y ∈ B'), (F.symm ⟨y, hy⟩ : Plane) = (G.symm ⟨y, hx⟩ : Plane)) :
    ∃ E : Plane ≃ₜ Plane, ∀ x (hx : x ∈ A), E x = (F ⟨x, hx⟩ : Plane) := by
  classical
  let f (x : Plane) : Plane :=
    if hx : x ∈ A then F ⟨x, hx⟩ else if hy : x ∈ B then G ⟨x, hy⟩ else 0
  let g (y : Plane) : Plane :=
    if hy : y ∈ A' then F.symm ⟨y, hy⟩ else if hx : y ∈ B' then G.symm ⟨y, hx⟩ else 0
  have hfA (x : Plane) (hx : x ∈ A) : f x = (F ⟨x, hx⟩ : Plane) := by simp [f, hx]
  have hfB (x : Plane) (hx : x ∈ B) : f x = (G ⟨x, hx⟩ : Plane) := by
    by_cases hy : x ∈ A
    · exact (hfA x hy).trans (hF x hy hx)
    · simp [f, hy, hx]
  have hgA (y : Plane) (hy : y ∈ A') : g y = (F.symm ⟨y, hy⟩ : Plane) := by simp [g, hy]
  have hgB (y : Plane) (hy : y ∈ B') : g y = (G.symm ⟨y, hy⟩ : Plane) := by
    by_cases hx : y ∈ A'
    · exact (hgA y hx).trans (hG y hx hy)
    · simp [g, hx, hy]
  have hf : Continuous f := by
    apply continuous_of_closed_cover hA hB hcov
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp F.continuous).congr fun x => (hfA x x.property).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp G.continuous).congr fun x => (hfB x x.property).symm
  have hg : Continuous g := by
    apply continuous_of_closed_cover hA' hB' hcov'
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp F.symm.continuous).congr fun x => (hgA x x.property).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp G.symm.continuous).congr fun x => (hgB x x.property).symm
  refine ⟨⟨⟨f, g, ?_, ?_⟩, hf, hg⟩, hfA⟩
  · intro x
    have hx : x ∈ A ∪ B := by rw [hcov]; exact mem_univ x
    rcases hx with hx | hx
    · rw [hfA x hx, hgA _ (F ⟨x, hx⟩).property]
      exact congrArg Subtype.val (F.symm_apply_apply ⟨x, hx⟩)
    · rw [hfB x hx, hgB _ (G ⟨x, hx⟩).property]
      exact congrArg Subtype.val (G.symm_apply_apply ⟨x, hx⟩)
  · intro y
    have hy : y ∈ A' ∪ B' := by rw [hcov']; exact mem_univ y
    rcases hy with hy | hy
    · rw [hgA y hy, hfA _ (F.symm ⟨y, hy⟩).property]
      exact congrArg Subtype.val (F.apply_symm_apply ⟨y, hy⟩)
    · rw [hgB y hy, hfB _ (G.symm ⟨y, hy⟩).property]
      exact congrArg Subtype.val (G.apply_symm_apply ⟨y, hy⟩)

end

theorem main : H1 → H2 → OMA.R_mo_510489_R1.H1 := by
  classical
  intro hi ho C e
  let S := sphere (0 : Plane) 1
  let L (K : Set Plane) := K ∪ {x | x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)}
  let R (K : Set Plane) := K ∪ {x | x ∉ K ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x)}
  have hS : IsClosed S := isClosed_sphere
  have hC : IsClosed C := by
    have him : (fun x : S => (e x : Plane)) '' univ = C := by
      ext y
      constructor
      · rintro ⟨x, _, rfl⟩
        exact (e x).property
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [← him]
    exact (isCompact_univ.image (continuous_subtype_val.comp e.continuous)).isClosed
  have hL (K : Set Plane) (hK : IsClosed K) : IsClosed (L K) := by
    have h : (L K)ᶜ = {x | x ∉ K ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x)} := by
      ext x
      change ¬ (x ∈ K ∨ x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)) ↔
        x ∉ K ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x)
      tauto
    rw [← isOpen_compl_iff, h]
    exact isOpen_component_union hK (fun A => ¬ Bornology.IsBounded A)
  have hR (K : Set Plane) (hK : IsClosed K) : IsClosed (R K) := by
    have h : (R K)ᶜ = {x | x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)} := by
      ext x
      change ¬ (x ∈ K ∨ x ∉ K ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x)) ↔
        x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)
      tauto
    rw [← isOpen_compl_iff, h]
    exact isOpen_component_union hK Bornology.IsBounded
  have hcov (K : Set Plane) : L K ∪ R K = univ := by
    ext x
    change (x ∈ K ∨ x ∉ K ∧ Bornology.IsBounded (connectedComponentIn Kᶜ x)) ∨
      (x ∈ K ∨ x ∉ K ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x)) ↔ x ∈ univ
    simp only [mem_univ, iff_true]
    tauto
  have hoverlap (K : Set Plane) {x : Plane} (hxl : x ∈ L K) (hxr : x ∈ R K) : x ∈ K := by
    rcases hxl with hx | ⟨_, hb⟩
    · exact hx
    · rcases hxr with hx | ⟨_, hn⟩
      · exact hx
      · exact (hn hb).elim
  obtain ⟨F, hF⟩ := hi ⟨Homeomorph.refl S⟩ ⟨e⟩ e
  obtain ⟨G, hG⟩ := ho hi ⟨Homeomorph.refl S⟩ ⟨e⟩ e
  have hfg (x : Plane) (hx : x ∈ L S) (hy : x ∈ R S) :
      (F ⟨x, hx⟩ : Plane) = (G ⟨x, hy⟩ : Plane) := by
    let z : S := ⟨x, hoverlap S hx hy⟩
    exact (hF z).trans (hG z).symm
  have hgf (y : Plane) (hy : y ∈ L C) (hx : y ∈ R C) :
      (F.symm ⟨y, hy⟩ : Plane) = (G.symm ⟨y, hx⟩ : Plane) := by
    let z : S := e.symm ⟨y, hoverlap C hy hx⟩
    have hz : (e z : Plane) = y := congrArg Subtype.val (e.apply_symm_apply _)
    have hFz : F ⟨z, Or.inl z.property⟩ = ⟨y, hy⟩ := Subtype.ext ((hF z).trans hz)
    have hGz : G ⟨z, Or.inl z.property⟩ = ⟨y, hx⟩ := Subtype.ext ((hG z).trans hz)
    rw [← hFz, ← hGz, F.symm_apply_apply, G.symm_apply_apply]
  obtain ⟨E, hE⟩ := glue_closed_cover (hL S hS) (hR S hS) (hL C hC) (hR C hC)
    (hcov S) (hcov C) F G hfg hgf
  have he (x : S) : E x = (e x : Plane) := (hE x (Or.inl x.property)).trans (hF x)
  refine ⟨E, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [he ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro y hy
    let x := e.symm ⟨y, hy⟩
    exact ⟨x, x.property, (he x).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩

end OMA.R_mo_510489_R1_H1_R1
