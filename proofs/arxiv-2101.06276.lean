import OMAStatements.S_arxiv_2101_06276
import Mathlib

open OMA.S_arxiv_2101_06276

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_06276.main := by
  intro K G V _ _ _ _ _ _ _ ρ g h
  let F : (V × V × V) →ₗ[K] (V × V × V × V) :=
    { toFun := fun ⟨a,b,c⟩ => (a-b,a-ρ g b,a-c,a-ρ h c)
      map_add' := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩; ext <;> simp <;> abel
      map_smul' := by rintro r ⟨a,b,c⟩; ext <;> simp [smul_sub] }
  let W := Submodule.span K (rel ρ g h)
  have hw : W = F.range := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨v,hv|hv|hv⟩ <;> subst x
      · exact ⟨(v,0,0), by simp [F]⟩
      · exact ⟨(0,-v,0), by simp [F]⟩
      · exact ⟨(0,0,-v), by simp [F]⟩
    · rintro x ⟨⟨a,b,c⟩,rfl⟩
      have ha : (a,a,a,a) ∈ W := Submodule.subset_span ⟨a, Or.inl rfl⟩
      have hb : (b,ρ g b,0,0) ∈ W := Submodule.subset_span ⟨b, Or.inr (Or.inl rfl)⟩
      have hc : (0,0,c,ρ h c) ∈ W := Submodule.subset_span ⟨c, Or.inr (Or.inr rfl)⟩
      simpa [F, Prod.sub_def] using W.sub_mem (W.sub_mem ha hb) hc
  let A := ρ g - 1
  let B := ρ h - 1
  let I := A.ker ⊓ B.ker
  have hk (a b c : V) : (a,b,c) ∈ F.ker ↔ a = b ∧ a = c ∧ a ∈ I := by
    norm_num [F, W, A, B, I, rel, hw] at *
    grind
  let E : F.ker ≃ₗ[K] I :=
    { toFun := fun x => ⟨x.val.1, ((hk _ _ _).mp x.property).2.2⟩
      invFun := fun x => ⟨(x.val,x.val,x.val),(hk _ _ _).mpr ⟨rfl,rfl,x.property⟩⟩
      left_inv := by rintro ⟨⟨a,b,c⟩,hx⟩; obtain ⟨rfl,rfl,_⟩ := (hk _ _ _).mp hx; rfl
      right_inv := by intro x; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  change Module.finrank K (_ ⧸ W) = Module.finrank K ((_ ⧸ A.range) × (_ ⧸ B.range) × (_ ⧸ (A.ker ⊔ B.ker)))
  rw [hw]
  have h1 := F.range.finrank_quotient_add_finrank
  have h2 := F.finrank_range_add_finrank_ker
  have h3 := E.finrank_eq
  change Module.finrank K F.ker = Module.finrank K ↥(A.ker ⊓ B.ker) at h3
  have h4 := A.ker.finrank_sup_add_finrank_inf_eq B.ker
  have h5 := A.finrank_range_add_finrank_ker
  have h6 := B.finrank_range_add_finrank_ker
  have h7 := A.range.finrank_quotient_add_finrank
  have h8 := B.range.finrank_quotient_add_finrank
  have h9 := (A.ker ⊔ B.ker).finrank_quotient_add_finrank
  simp only [Module.finrank_prod] at h1 h2 ⊢
  omega
