import OMAStatements.S_mo_132674

open OMA.S_mo_132674

namespace OMA.P_mo_132674

theorem sp_refl {X : Type} [TopologicalSpace X] (f : X → ℂ) (D : Set X) (s : ℂ) :
    SamePair f D s s := ⟨Homeomorph.refl _, fun _ => Iff.rfl⟩

theorem sp_symm {X : Type} [TopologicalSpace X] (f : X → ℂ) (D : Set X) {s t : ℂ}
    (h : SamePair f D s t) : SamePair f D t s := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x => ?_⟩
  have := he (e.symm x)
  rw [Homeomorph.apply_symm_apply] at this
  exact this.symm

theorem sp_trans {X : Type} [TopologicalSpace X] (f : X → ℂ) (D : Set X) {r s t : ℂ}
    (h1 : SamePair f D r s) (h2 : SamePair f D s t) : SamePair f D r t := by
  obtain ⟨e1, h1⟩ := h1
  obtain ⟨e2, h2⟩ := h2
  exact ⟨e1.trans e2, fun x => (h1 x).trans (h2 (e1 x))⟩

theorem chart_sp {X : Type} [TopologicalSpace X] (f : X → ℂ) (D : Set X) {t : ℂ}
    (h : PairChart f D t) : ∃ U : Set ℂ, IsOpen U ∧ t ∈ U ∧ ∀ s ∈ U, SamePair f D s t := by
  obtain ⟨U, hU, htU, e, he1, he2⟩ := h
  refine ⟨U, hU, htU, fun s hs => ?_⟩
  have mem : ∀ x : (f ⁻¹' {s} : Set X), x.1 ∈ f ⁻¹' U := by
    intro x
    have hx : f x.1 = s := x.2
    show f x.1 ∈ U
    rw [hx]; exact hs
  have back : ∀ y : (f ⁻¹' {t} : Set X), (e.symm (⟨s, hs⟩, y)).1 ∈ f ⁻¹' {s} := by
    intro y
    have h1 := he1 (e.symm (⟨s, hs⟩, y))
    rw [Homeomorph.apply_symm_apply] at h1
    show f _ = s
    exact h1.symm
  let F : (f ⁻¹' {s} : Set X) ≃ₜ (f ⁻¹' {t} : Set X) :=
    { toFun := fun x => (e ⟨x.1, mem x⟩).2
      invFun := fun y => ⟨(e.symm (⟨s, hs⟩, y)).1, back y⟩
      left_inv := by
        intro x
        apply Subtype.ext
        have key : ((⟨s, hs⟩ : U), (e ⟨x.1, mem x⟩).2) = e ⟨x.1, mem x⟩ := by
          apply Prod.ext
          · apply Subtype.ext
            rw [he1]
            exact x.2.symm
          · rfl
        simp only
        rw [key, Homeomorph.symm_apply_apply]
      right_inv := by
        intro y
        simp only
        rw [Homeomorph.apply_symm_apply]
      continuous_toFun := by
        apply continuous_snd.comp
        apply e.continuous.comp
        exact Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply continuous_subtype_val.comp
        apply e.symm.continuous.comp
        exact Continuous.prodMk continuous_const continuous_id }
  exact ⟨F, fun x => he2 ⟨x.1, mem x⟩⟩

end OMA.P_mo_132674

open OMA.P_mo_132674 in
theorem OMA.solution : type_of% @OMA.S_mo_132674.main := by
  intro X _ f D E hE hchart
  have hconn : IsPreconnected Eᶜ :=
    (hE.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isConnected.isPreconnected
  have hdense : Dense Eᶜ := hE.countable.dense_compl ℝ
  -- every point off E has a neighborhood of same pairs
  have loc : ∀ x ∉ E, ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ ∀ s ∈ U, SamePair f D s x :=
    fun x hx => chart_sp f D (hchart x hx)
  have partA : ∀ s ∉ E, ∀ t ∉ E, SamePair f D s t := by
    intro s hs t ht
    by_contra hst
    let S : Set ℂ := {r | SamePair f D r t}
    have h := hconn (interior S) (interior Sᶜ) isOpen_interior isOpen_interior ?_ ?_ ?_
    · obtain ⟨z, _, hz1, hz2⟩ := h
      exact (interior_subset hz2) (interior_subset hz1)
    · intro x hx
      obtain ⟨U, hU, hxU, hUx⟩ := loc x hx
      by_cases hxt : SamePair f D x t
      · left
        rw [mem_interior]
        exact ⟨U, fun r hr => sp_trans f D (hUx r hr) hxt, hU, hxU⟩
      · right
        rw [mem_interior]
        refine ⟨U, fun r hr hrt => hxt ?_, hU, hxU⟩
        exact sp_trans f D (sp_symm f D (hUx r hr)) hrt
    · obtain ⟨U, hU, htU, hUt⟩ := loc t ht
      refine ⟨t, ht, ?_⟩
      rw [mem_interior]
      exact ⟨U, fun r hr => hUt r hr, hU, htU⟩
    · obtain ⟨U, hU, hsU, hUs⟩ := loc s hs
      refine ⟨s, hs, ?_⟩
      rw [mem_interior]
      refine ⟨U, fun r hr hrt => hst ?_, hU, hsU⟩
      exact sp_trans f D (sp_symm f D (hUs r hr)) hrt
  refine ⟨partA, ?_⟩
  intro t₀ h₀ t ht
  obtain ⟨U, hU, h0U, hU0⟩ := chart_sp f D h₀
  obtain ⟨s, hsU, hsE⟩ := hdense.inter_open_nonempty U hU ⟨t₀, h0U⟩
  exact sp_trans f D (sp_symm f D (hU0 s hsU)) (partA s hsE t ht)
