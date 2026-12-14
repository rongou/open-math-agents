import OMAStatements.S_mo_242894
import Mathlib
open OMA.S_mo_242894

def OMA.S_mo_242894.bcx1 (K : Type) [Field K] : CechDolbeaultBicomplex K (fun _ _ _ => K) where
  δ p r s := (if p = 0 ∧ r = 0 ∧ s = 0 then (1 : K) else 0) • LinearMap.id
  del p r s := (if p = 0 ∧ r = 0 ∧ s = 0 then (1 : K) else 0) • LinearMap.id
  dbar _ _ _ := 0
  δ_sq p r s x := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply]; split_ifs <;> first | omega | simp_all
  del_sq p r s x := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply]; split_ifs <;> first | omega | simp_all
  dbar_sq p r s x := by simp
  del_dbar_anticomm p r s x := by simp
  δ_del_comm p r s x := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply]; split_ifs <;> first | omega | simp_all
  δ_dbar_comm p r s x := by simp

def OMA.S_mo_242894.bcx2 (K : Type) [Field K] : CechDolbeaultBicomplex K (fun _ _ _ => K) where
  δ p r s := (if (p = 1 ∧ r = 0 ∧ s = 0) ∨ (p = 0 ∧ r = 1 ∧ s = 0) then (1 : K) else 0) •
    LinearMap.id
  del p r s := (if p = 1 ∧ r = 0 ∧ s = 0 then (1 : K) else 0) • LinearMap.id
  dbar p r s := (if p = 0 ∧ r = 1 ∧ s = 0 then (1 : K) else 0) • LinearMap.id
  δ_sq p r s x := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply]; split_ifs <;> first | omega | simp_all
  del_sq p r s x := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply]; split_ifs <;> first | omega | simp_all
  dbar_sq p r s x := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply]; split_ifs <;> first | omega | simp_all
  del_dbar_anticomm p r s x := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply]; split_ifs <;> first | omega | simp_all
  δ_del_comm p r s x := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply]; split_ifs <;> first | omega | simp_all
  δ_dbar_comm p r s x := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply]; split_ifs <;> first | omega | simp_all

set_option maxHeartbeats 2000000 in
/-- Parts 1–3 are direct bookkeeping with δ² = ∂² = ∂̄² = 0, ∂∂̄ + ∂̄∂ = 0 and the commutation of δ
with ∂, ∂̄: each total differential squares to zero componentwise, the cocycle conditions reduce to
these identities, and the class sums are coboundaries of f, (ℓ, θ, 0) and θ respectively. Part 4
uses explicit bicomplexes on K with identity/zero maps: in the first the difference (−1, 1, 0)
would need g = −1 and g = 1, so 2 = 0; in the second the curvature component blocks exactness. -/
theorem OMA.solution : type_of% @OMA.S_mo_242894.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ C _ _ B
    refine ⟨fun f => ?_, fun v => ?_, fun θ => ?_⟩
    · have h1 : B.δ 1 0 0 (B.δ 0 0 0 f) = 0 := B.δ_sq 0 0 0 f
      have h2 : B.δ 0 1 0 (B.del 0 0 0 f) = B.del 1 0 0 (B.δ 0 0 0 f) := B.δ_del_comm 0 0 0 f
      have h3 : B.δ 0 0 1 (B.dbar 0 0 0 f) = B.dbar 1 0 0 (B.δ 0 0 0 f) := B.δ_dbar_comm 0 0 0 f
      have h4 : B.del 0 1 0 (B.del 0 0 0 f) = 0 := B.del_sq 0 0 0 f
      have h5 : B.dbar 0 1 0 (B.del 0 0 0 f) = -B.del 0 0 1 (B.dbar 0 0 0 f) :=
        eq_neg_of_add_eq_zero_right (B.del_dbar_anticomm 0 0 0 f)
      have h6 : B.dbar 0 0 1 (B.dbar 0 0 0 f) = 0 := B.dbar_sq 0 0 0 f
      simp only [totDR01, totDR12, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, h3, h4, h5, h6,
        neg_add_cancel]
      rfl
    · obtain ⟨a, b, c⟩ := v
      have F1 : B.δ 2 0 0 (B.δ 1 0 0 a) = 0 := B.δ_sq 1 0 0 a
      have F2 : B.δ 1 1 0 (B.del 1 0 0 a) = B.del 2 0 0 (B.δ 1 0 0 a) := B.δ_del_comm 1 0 0 a
      have F3 : B.δ 1 1 0 (B.δ 0 1 0 b) = 0 := B.δ_sq 0 1 0 b
      have F4 : B.δ 1 0 1 (B.dbar 1 0 0 a) = B.dbar 2 0 0 (B.δ 1 0 0 a) := B.δ_dbar_comm 1 0 0 a
      have F5 : B.δ 1 0 1 (B.δ 0 0 1 c) = 0 := B.δ_sq 0 0 1 c
      have F6 : B.del 1 1 0 (B.del 1 0 0 a) = 0 := B.del_sq 1 0 0 a
      have F7 : B.δ 0 2 0 (B.del 0 1 0 b) = B.del 1 1 0 (B.δ 0 1 0 b) := B.δ_del_comm 0 1 0 b
      have F8 : B.del 1 0 1 (B.dbar 1 0 0 a) = -B.dbar 1 1 0 (B.del 1 0 0 a) :=
        eq_neg_of_add_eq_zero_left (B.del_dbar_anticomm 1 0 0 a)
      have F9 : B.δ 0 1 1 (B.dbar 0 1 0 b) = B.dbar 1 1 0 (B.δ 0 1 0 b) := B.δ_dbar_comm 0 1 0 b
      have F10 : B.δ 0 1 1 (B.del 0 0 1 c) = B.del 1 0 1 (B.δ 0 0 1 c) := B.δ_del_comm 0 0 1 c
      have F11 : B.dbar 1 0 1 (B.dbar 1 0 0 a) = 0 := B.dbar_sq 1 0 0 a
      have F12 : B.δ 0 0 2 (B.dbar 0 0 1 c) = B.dbar 1 0 1 (B.δ 0 0 1 c) := B.δ_dbar_comm 0 0 1 c
      have F13 : B.del 0 2 0 (B.del 0 1 0 b) = 0 := B.del_sq 0 1 0 b
      have F14 : B.del 0 1 1 (B.dbar 0 1 0 b) = -B.dbar 0 2 0 (B.del 0 1 0 b) :=
        eq_neg_of_add_eq_zero_left (B.del_dbar_anticomm 0 1 0 b)
      have F15 : B.del 0 1 1 (B.del 0 0 1 c) = 0 := B.del_sq 0 0 1 c
      have F16 : B.dbar 0 1 1 (B.dbar 0 1 0 b) = 0 := B.dbar_sq 0 1 0 b
      have F17 : B.del 0 0 2 (B.dbar 0 0 1 c) = -B.dbar 0 1 1 (B.del 0 0 1 c) :=
        eq_neg_of_add_eq_zero_left (B.del_dbar_anticomm 0 0 1 c)
      have F18 : B.dbar 0 0 2 (B.dbar 0 0 1 c) = 0 := B.dbar_sq 0 0 1 c
      simp only [totDR12, totDR23, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_neg, F1, F2, F3,
        F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14, F15, F16, F17, F18]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
        (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))))))
      all_goals (repeat (first | simp only [Prod.fst_zero] | simp only [Prod.snd_zero]))
      all_goals abel
    · have G1 : B.δ 1 1 0 (B.δ 0 1 0 θ) = 0 := B.δ_sq 0 1 0 θ
      have G2 : B.δ 0 1 1 (B.dbar 0 1 0 θ) = B.dbar 1 1 0 (B.δ 0 1 0 θ) := B.δ_dbar_comm 0 1 0 θ
      have G3 : B.dbar 0 1 1 (B.dbar 0 1 0 θ) = 0 := B.dbar_sq 0 1 0 θ
      simp only [totDbar01, totDbar12, LinearMap.coe_mk, AddHom.coe_mk, G1, G2, G3,
        neg_add_cancel]
      rfl
  · intro R _ C _ _ B f hd hb c β
    have e1 : B.δ 1 0 0 c = 0 := B.δ_sq 0 0 0 f
    have e2 : B.del 1 0 0 c = 0 := (B.δ_del_comm 0 0 0 f).symm.trans hb
    have e3 : B.dbar 1 0 0 c = 0 := by
      have h := (B.δ_dbar_comm 0 0 0 f).symm
      rw [hd, map_zero] at h
      exact h
    have e4 : B.δ 0 1 0 β = 0 := hb
    have e5 : B.del 0 1 0 β = 0 := B.del_sq 0 0 0 f
    have e6 : B.dbar 0 1 0 β = 0 := by
      have h : B.del 0 0 1 (B.dbar 0 0 0 f) + B.dbar 0 1 0 (B.del 0 0 0 f) = 0 :=
        B.del_dbar_anticomm 0 0 0 f
      rw [hd, map_zero] at h
      exact (zero_add _).symm.trans h
    have hc : ((c, 0, 0) : TotDR1 C) ∈ LinearMap.ker (totDR12 B) := by
      rw [LinearMap.mem_ker]
      simp only [totDR12, LinearMap.coe_mk, AddHom.coe_mk]
      rw [e1, e2, e3]
      simp
    have hβ : ((0, β, 0) : TotDR1 C) ∈ LinearMap.ker (totDR12 B) := by
      rw [LinearMap.mem_ker]
      simp only [totDR12, LinearMap.coe_mk, AddHom.coe_mk]
      rw [e4, e5, e6]
      simp
    refine ⟨hc, hβ, ?_⟩
    rw [eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, LinearMap.mem_range]
    refine ⟨f, ?_⟩
    show (B.δ 0 0 0 f, B.del 0 0 0 f, B.dbar 0 0 0 f) =
      ((0 : C 1 0 0), β, (0 : C 0 0 1)) + (c, (0 : C 0 1 0), (0 : C 0 0 1))
    rw [hd]
    simp only [Prod.mk_add_mk, zero_add, add_zero]
    try rfl
  · intro R _ C _ _ B ℓ θ h1 h2 h3 c α Ω
    have eα2 : B.dbar 1 1 0 α = 0 := by
      have h : B.del 1 0 1 (B.dbar 1 0 0 ℓ) + B.dbar 1 1 0 (B.del 1 0 0 ℓ) = 0 :=
        B.del_dbar_anticomm 1 0 0 ℓ
      rw [h1, map_zero] at h
      exact (zero_add _).symm.trans h
    have eα1 : B.δ 1 1 0 α = 0 := by
      show B.δ 1 1 0 (B.del 1 0 0 ℓ) = 0
      rw [← h2]
      exact B.δ_sq 0 1 0 θ
    have eΩ1 : B.δ 0 1 1 Ω = 0 := by
      have h := B.δ_dbar_comm 0 1 0 θ
      rw [h2] at h
      exact h.trans eα2
    have eΩ2 : B.del 0 1 1 Ω = 0 := by
      have h : B.del 0 1 1 (B.dbar 0 1 0 θ) + B.dbar 0 2 0 (B.del 0 1 0 θ) = 0 :=
        B.del_dbar_anticomm 0 1 0 θ
      rw [h3, map_zero] at h
      exact (add_zero _).symm.trans h
    have eΩ3 : B.dbar 0 1 1 Ω = 0 := B.dbar_sq 0 1 0 θ
    have ec1 : B.δ 2 0 0 c = 0 := B.δ_sq 1 0 0 ℓ
    have ec2 : B.del 2 0 0 c = 0 := by
      have h := B.δ_del_comm 1 0 0 ℓ
      rw [← h2] at h
      exact h.symm.trans (B.δ_sq 0 1 0 θ)
    have ec3 : B.dbar 2 0 0 c = 0 := by
      have h := B.δ_dbar_comm 1 0 0 ℓ
      rw [h1, map_zero] at h
      exact h.symm
    refine ⟨⟨eΩ1, eΩ2, eΩ3⟩, ?_, ?_⟩
    · have hc : ((c, 0, 0, 0, 0, 0) : TotDR2 C) ∈ LinearMap.ker (totDR23 B) := by
        rw [LinearMap.mem_ker]
        simp only [totDR23, LinearMap.coe_mk, AddHom.coe_mk]
        rw [ec1, ec2, ec3]
        simp
      have hΩ : ((0, 0, 0, 0, Ω, 0) : TotDR2 C) ∈ LinearMap.ker (totDR23 B) := by
        rw [LinearMap.mem_ker]
        simp only [totDR23, LinearMap.coe_mk, AddHom.coe_mk]
        rw [eΩ1, eΩ2, eΩ3]
        simp
      refine ⟨hc, hΩ, ?_⟩
      rw [eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨(ℓ, θ, 0), ?_⟩
      show (B.δ 1 0 0 ℓ, -B.del 1 0 0 ℓ + B.δ 0 1 0 θ, -B.dbar 1 0 0 ℓ + B.δ 0 0 1 0,
          B.del 0 1 0 θ, B.dbar 0 1 0 θ + B.del 0 0 1 0, B.dbar 0 0 1 0) =
        ((c, 0, 0, 0, 0, 0) : TotDR2 C) + ((0, 0, 0, 0, Ω, 0) : TotDR2 C)
      rw [h1, h2, h3]
      simp only [map_zero, neg_add_cancel, neg_zero, add_zero, zero_add, Prod.mk_add_mk]
      try rfl
    · have hα : ((α, 0) : TotDbar1 C) ∈ LinearMap.ker (totDbar12 B) := by
        rw [LinearMap.mem_ker]
        simp only [totDbar12, LinearMap.coe_mk, AddHom.coe_mk]
        rw [eα1, eα2]
        simp
      have hΩ : ((0, Ω) : TotDbar1 C) ∈ LinearMap.ker (totDbar12 B) := by
        rw [LinearMap.mem_ker]
        simp only [totDbar12, LinearMap.coe_mk, AddHom.coe_mk]
        rw [eΩ1, eΩ3]
        simp
      refine ⟨hα, hΩ, ?_⟩
      rw [eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, LinearMap.mem_range]
      refine ⟨θ, ?_⟩
      show (B.δ 0 1 0 θ, B.dbar 0 1 0 θ) = ((α, 0) : TotDbar1 C) + ((0, Ω) : TotDbar1 C)
      rw [h2]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
      try rfl
  · intro K _ h2K
    refine ⟨⟨bcx1 K, 1, by simp [bcx1], by simp [bcx1], ?_⟩,
      ⟨bcx2 K, 1, 1, by simp [bcx2], by simp [bcx2], by simp [bcx2], ?_, ?_⟩⟩
    · have hc : (((bcx1 K).δ 0 0 0 1, 0, 0) : TotDR1 (fun _ _ _ => K)) ∈
          LinearMap.ker (totDR12 (bcx1 K)) := by
        rw [LinearMap.mem_ker]; simp [totDR12, bcx1]
      have hβ : ((0, (bcx1 K).del 0 0 0 1, 0) : TotDR1 (fun _ _ _ => K)) ∈
          LinearMap.ker (totDR12 (bcx1 K)) := by
        rw [LinearMap.mem_ker]; simp [totDR12, bcx1]
      refine ⟨hc, hβ, ?_⟩
      intro h
      rw [Submodule.Quotient.eq, Submodule.mem_comap, LinearMap.mem_range] at h
      obtain ⟨g, hg⟩ := h
      simp only [Submodule.subtype_apply, Submodule.coe_sub] at hg
      have e1 := congrArg Prod.fst hg
      have e2 := congrArg (fun x => x.2.1) hg
      simp [totDR01, bcx1] at e1 e2
      apply h2K
      first
        | linear_combination e1 - e2
        | linear_combination e2 - e1
        | linear_combination -e1 - e2
        | linear_combination e1 + e2
    · have hc : (((bcx2 K).δ 1 0 0 1, 0, 0, 0, 0, 0) : TotDR2 (fun _ _ _ => K)) ∈
          LinearMap.ker (totDR23 (bcx2 K)) := by
        rw [LinearMap.mem_ker]; simp [totDR23, bcx2]
      refine ⟨hc, ?_⟩
      intro h
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range] at h
      obtain ⟨v, hv⟩ := h
      simp only [Submodule.subtype_apply] at hv
      have e1 := congrArg Prod.fst hv
      have e2 := congrArg (fun x => x.2.1) hv
      have e5 := congrArg (fun x => x.2.2.2.2.1) hv
      simp [totDR12, bcx2] at e1 e2 e5
      simp_all
    · have hα : (((bcx2 K).del 1 0 0 1, 0) : TotDbar1 (fun _ _ _ => K)) ∈
          LinearMap.ker (totDbar12 (bcx2 K)) := by
        rw [LinearMap.mem_ker]; simp [totDbar12, bcx2]
      refine ⟨hα, ?_⟩
      intro h
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range] at h
      obtain ⟨t, ht⟩ := h
      simp only [Submodule.subtype_apply] at ht
      have e1 := congrArg Prod.fst ht
      have e2 := congrArg Prod.snd ht
      simp [totDbar01, bcx2] at e1 e2
      simp_all
