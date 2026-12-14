import OMAStatements.S_mo_337282
import Mathlib

-- Problem: mo-337282
-- Upstream: https://mathoverflow.net/questions/337282
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe w v u r


namespace OMA.Aux_mo_337282

private theorem pushout_shortExact {C : Type*} [Category* C] [Abelian C]
    {S : ShortComplex C} (hs : S.ShortExact) {A : C} (f : S.X₁ ⟶ A) :
    (OMA.S_mo_337282.extension S f).ShortExact := by
  let T := OMA.S_mo_337282.extension S f
  let : Mono S.f := hs.mono_f
  let : Epi S.g := hs.epi_g
  have left : pushout.inl S.f f ≫ T.g = S.g := by
    exact pushout.inl_desc _ _ _
  have : Epi T.g := by
    have : Epi (pushout.inl S.f f ≫ T.g) := left.symm ▸ hs.epi_g
    exact epi_of_epi (pushout.inl S.f f) T.g
  have cok : IsColimit (CokernelCofork.ofπ T.g T.zero) := by
    apply CokernelCofork.IsColimit.ofπ'
    intro B k hk
    have h : S.f ≫ (pushout.inl S.f f ≫ k) = 0 := by
      rw [← Category.assoc, pushout.condition, Category.assoc]
      change f ≫ (T.f ≫ k) = 0
      rw [hk, comp_zero]
    refine ⟨hs.exact.desc (pushout.inl S.f f ≫ k) h, ?_⟩
    apply pushout.hom_ext
    · rw [← Category.assoc, left, hs.exact.g_desc]
    · change T.f ≫ (T.g ≫ _) = T.f ≫ k
      rw [T.zero_assoc, hk, zero_comp]
  exact ShortComplex.ShortExact.mk' (T.exact_of_g_is_cokernel cok)
    (show Mono (pushout.inr S.f f) from inferInstance) inferInstance

end OMA.Aux_mo_337282

theorem OMA.solution : type_of% @OMA.S_mo_337282.main := by
  intro C _ _ _ R _ p n hn K G A ρ i hz hs
  have hA : (p ^ n) • 𝟙 A = 0 := by
    have hcast : ((p ^ n : ℕ) : R) = 0 := by simpa only [Nat.cast_pow] using hn
    have h := congrArg ρ hcast
    rw [map_natCast, map_zero] at h
    simpa only [← nsmul_one, End.one_def] using h
  have : Epi ((p ^ n) • 𝟙 G) := hs.epi_g
  have hom_zero (f : G ⟶ A) : ((p ^ n) • 𝟙 G) ≫ f = 0 ∧ f = 0 := by
    have h : ((p ^ n) • 𝟙 G) ≫ f = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp,
        ← Category.comp_id f, ← Preadditive.comp_nsmul, hA, comp_zero]
    exact ⟨h, (cancel_epi ((p ^ n) • 𝟙 G)).mp (h.trans (by simp))⟩
  have ext_zero (x : Abelian.Ext G A 1) :
      (Ext.mk₀ ((p ^ n) • 𝟙 G)).comp x (zero_add 1) = 0 := by
    calc
      _ = (p ^ n) • x := by
        change (x.postcomp G (zero_add 1)) (Ext.addEquiv₀.symm ((p ^ n) • 𝟙 G)) = _
        rw [map_nsmul, map_nsmul, Ext.addEquiv₀_symm_apply]
        change (p ^ n) • (Ext.mk₀ (𝟙 G)).comp x (zero_add 1) = _
        rw [Ext.mk₀_id_comp]
      _ = x.comp (Ext.mk₀ ((p ^ n) • 𝟙 A)) (add_zero 1) := by
        symm
        change (x.precomp A (add_zero 1)) (Ext.addEquiv₀.symm ((p ^ n) • 𝟙 A)) = _
        rw [map_nsmul, map_nsmul, Ext.addEquiv₀_symm_apply]
        change (p ^ n) • x.comp (Ext.mk₀ (𝟙 A)) (add_zero 1) = _
        rw [Ext.comp_mk₀_id]
      _ = 0 := by simp [hA, Ext.mk₀_zero, Ext.comp_zero]
  refine ⟨hom_zero, ext_zero, ?_⟩
  let d : (K ⟶ A) →+ Abelian.Ext G A 1 :=
    (hs.extClass.precomp A (add_zero 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  have bd : Function.Bijective d := by
    constructor
    · apply (injective_iff_map_eq_zero d).mpr
      intro f hf
      change hs.extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 at hf
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hs A (Ext.mk₀ f) (add_zero 1) hf
      obtain ⟨g, rfl⟩ := Ext.mk₀_bijective G A |>.surjective y
      rw [(hom_zero g).2, Ext.mk₀_zero, Ext.comp_zero] at hy
      exact (Ext.mk₀_eq_zero_iff f).mp hy.symm
    · intro x
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hs A x (ext_zero x) (add_zero 1)
      obtain ⟨f, rfl⟩ := Ext.mk₀_bijective K A |>.surjective y
      exact ⟨f, hy⟩
  refine ⟨AddEquiv.ofBijective d bd, fun f => ⟨rfl, ?_⟩⟩
  let S : ShortComplex C := ShortComplex.mk i ((p ^ n) • 𝟙 G) hz
  let T := OMA.S_mo_337282.extension S f
  have ht : T.ShortExact := OMA.Aux_mo_337282.pushout_shortExact hs f
  let ψ : S ⟶ T :=
    { τ₁ := f
      τ₂ := pushout.inl S.f f
      τ₃ := 𝟙 G
      comm₁₂ := (pushout.condition (f := S.f) (g := f)).symm
      comm₂₃ := by
        rw [Category.comp_id]
        exact pushout.inl_desc _ _ _ }
  refine ⟨ht, ?_⟩
  have h := hs.extClass_naturality ht ψ
  change hs.extClass.comp (Ext.mk₀ f) (add_zero 1) =
    (Ext.mk₀ (𝟙 G)).comp ht.extClass (zero_add 1) at h
  rw [Ext.mk₀_id_comp] at h
  exact h.symm
