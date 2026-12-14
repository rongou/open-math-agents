import OMAStatements.S_mo_308982

namespace OMA_mo_308982_proof

open OMA.S_mo_308982

private def cliffordGens {V T : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [Ring T] [Algebra ℝ T] [TopologicalSpace T]
    (ι : V →L[ℝ] T) (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Set T :=
  { t | ∃ (a b : T) (x y : V),
      t = a * (ι x * ι y + ι y * ι x - (2 * q x y) • (1 : T)) * b }

private def cliffordIdeal {V T : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [Ring T] [Algebra ℝ T] [TopologicalSpace T] [IsTopologicalRing T]
    (ι : V →L[ℝ] T) (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : AddSubgroup T :=
  (AddSubgroup.closure (cliffordGens ι q)).topologicalClosure

private lemma cliffordIdeal_mul_left {V T : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [Ring T] [Algebra ℝ T] [TopologicalSpace T] [IsTopologicalRing T]
    (ι : V →L[ℝ] T) (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a : T) {x : T}
    (hx : x ∈ cliffordIdeal ι q) : a * x ∈ cliffordIdeal ι q := by
  have hmaps : Set.MapsTo (fun y : T => a * y)
      (AddSubgroup.closure (cliffordGens ι q) : Set T)
      (AddSubgroup.closure (cliffordGens ι q) : Set T) := by
    intro y hy
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨u, v, x₁, y₁, rfl⟩
      refine AddSubgroup.subset_closure ⟨a * u, v, x₁, y₁, ?_⟩
      simp [mul_assoc]
    · simp
    · intro u v _ _ hu hv
      dsimp only
      rw [mul_add]
      exact AddSubgroup.add_mem _ hu hv
    · intro u _ hu
      dsimp only
      rw [mul_neg]
      exact AddSubgroup.neg_mem _ hu
  exact hmaps.closure (continuous_const.mul continuous_id) hx

private lemma cliffordIdeal_mul_right {V T : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [Ring T] [Algebra ℝ T] [TopologicalSpace T] [IsTopologicalRing T]
    (ι : V →L[ℝ] T) (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {x : T} (b : T)
    (hx : x ∈ cliffordIdeal ι q) : x * b ∈ cliffordIdeal ι q := by
  have hmaps : Set.MapsTo (fun y : T => y * b)
      (AddSubgroup.closure (cliffordGens ι q) : Set T)
      (AddSubgroup.closure (cliffordGens ι q) : Set T) := by
    intro y hy
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨u, v, x₁, y₁, rfl⟩
      refine AddSubgroup.subset_closure ⟨u, v * b, x₁, y₁, ?_⟩
      simp [mul_assoc]
    · simp
    · intro u v _ _ hu hv
      dsimp only
      rw [add_mul]
      exact AddSubgroup.add_mem _ hu hv
    · intro u _ hu
      dsimp only
      rw [neg_mul]
      exact AddSubgroup.neg_mem _ hu
  exact hmaps.closure (continuous_id.mul continuous_const) hx

private def cliffordRel {V T : Type}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [Ring T] [Algebra ℝ T] [TopologicalSpace T] [IsTopologicalRing T]
    (ι : V →L[ℝ] T) (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : RingCon T where
  r x y := x - y ∈ cliffordIdeal ι q
  iseqv := {
    refl := fun x => by simp
    symm := fun {x y} h => by
      have := AddSubgroup.neg_mem _ h
      simpa [neg_sub] using this
    trans := fun {x y z} h₁ h₂ => by
      have := AddSubgroup.add_mem _ h₁ h₂
      simpa [sub_add_sub_cancel] using this
  }
  add' := fun {a b c d} h₁ h₂ => by
    have := AddSubgroup.add_mem _ h₁ h₂
    have heq : (a - b) + (c - d) = (a + c) - (b + d) := by abel
    rwa [heq] at this
  mul' := fun {a b c d} h₁ h₂ => by
    have hL := cliffordIdeal_mul_right ι q c h₁
    have hR := cliffordIdeal_mul_left ι q b h₂
    have := AddSubgroup.add_mem _ hL hR
    have heq : (a - b) * c + b * (c - d) = a * c - b * d := by
      rw [sub_mul, mul_sub]
      abel
    rwa [heq] at this

end OMA_mo_308982_proof

theorem OMA.solution : type_of% @OMA.S_mo_308982.main := by
  intro V T _ _ _ _ _ _ _ ι q hT
  let c := OMA_mo_308982_proof.cliffordRel ι q
  letI : TopologicalSpace c.Quotient := instTopologicalSpaceQuotient
  let algMap : ℝ →+* c.Quotient := c.mk'.comp (algebraMap ℝ T)
  have hcomm : ∀ (r : ℝ) (x : c.Quotient), algMap r * x = x * algMap r := by
    intro r x
    refine Quotient.inductionOn' x fun t => ?_
    change c.mk' (algebraMap ℝ T r * t) = c.mk' (t * algebraMap ℝ T r)
    rw [Algebra.commutes]
  letI : Algebra ℝ c.Quotient := algMap.toAlgebra' hcomm
  -- Show c.mk' is an open map, hence c.Quotient is a topological ring and T2Space.
  have hmk_open : IsOpenMap (c.mk' : T → c.Quotient) := by
    intro U hU
    change IsOpen ((c.mk' : T → c.Quotient) ⁻¹' (c.mk' '' U))
    have hpre : (c.mk' : T → c.Quotient) ⁻¹' (c.mk' '' U) =
        ⋃ k ∈ (OMA_mo_308982_proof.cliffordIdeal ι q : Set T), (fun x => x + k) ⁻¹' U := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨u, hu, hcu⟩
        have hdiff : u - x ∈ OMA_mo_308982_proof.cliffordIdeal ι q := by
          exact Quotient.exact' hcu
        refine ⟨u - x, hdiff, ?_⟩
        simpa [add_sub_cancel] using hu
      · rintro ⟨k, hk, hxk⟩
        refine ⟨x + k, hxk, ?_⟩
        apply Quotient.sound'
        show (x + k) - x ∈ OMA_mo_308982_proof.cliffordIdeal ι q
        simpa [add_sub_cancel_left] using hk
    rw [hpre]
    refine isOpen_biUnion fun k _ => hU.preimage (continuous_id.add continuous_const)
  have hqmap : Topology.IsQuotientMap (c.mk' : T → c.Quotient) :=
    hmk_open.isQuotientMap continuous_quot_mk c.mk'_surjective
  have hqprod : Topology.IsQuotientMap (Prod.map (c.mk' : T → c.Quotient) (c.mk' : T → c.Quotient)) :=
    (hmk_open.prodMap hmk_open).isQuotientMap (continuous_quot_mk.prodMap continuous_quot_mk)
      (c.mk'_surjective.prodMap c.mk'_surjective)
  letI : IsTopologicalRing c.Quotient := {
    continuous_add := by
      rw [hqprod.continuous_iff]
      exact continuous_quot_mk.comp continuous_add
    continuous_mul := by
      rw [hqprod.continuous_iff]
      exact continuous_quot_mk.comp continuous_mul
    continuous_neg := by
      rw [hqmap.continuous_iff]
      exact continuous_quot_mk.comp continuous_neg
  }
  letI : T2Space c.Quotient := by
    rw [t2_iff_isClosed_diagonal]
    have hclosed_K : IsClosed (OMA_mo_308982_proof.cliffordIdeal ι q : Set T) :=
      isClosed_closure
    have hpre_diag : Prod.map (c.mk' : T → c.Quotient) (c.mk' : T → c.Quotient) ⁻¹'
        Set.diagonal c.Quotient = (fun p : T × T => p.1 - p.2) ⁻¹'
        (OMA_mo_308982_proof.cliffordIdeal ι q : Set T) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Prod.map_apply, Set.mem_diagonal_iff]
      exact ⟨fun h => Quotient.exact' h, fun h => Quotient.sound' h⟩
    rw [← hqprod.isClosed_preimage, hpre_diag]
    exact hclosed_K.preimage continuous_sub
  let mkAlg : T →ₐ[ℝ] c.Quotient := {
    toRingHom := c.mk'
    commutes' := fun _ => rfl
  }
  let j : V →L[ℝ] c.Quotient := {
    toLinearMap := mkAlg.toLinearMap.comp ι.toLinearMap
    cont := continuous_quot_mk.comp ι.continuous
  }
  refine ⟨c.Quotient, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j, ?_, ?_⟩
  · intro x y
    have hmem : ι x * ι y + ι y * ι x - (2 * q x y) • (1 : T) ∈
        OMA_mo_308982_proof.cliffordIdeal ι q := by
      refine subset_closure (AddSubgroup.subset_closure ⟨1, 1, x, y, ?_⟩)
      simp
    have hzero : c.mk' (ι x * ι y + ι y * ι x - (2 * q x y) • (1 : T)) = 0 := by
      apply Quotient.sound'
      show (ι x * ι y + ι y * ι x - (2 * q x y) • (1 : T)) - 0 ∈
        OMA_mo_308982_proof.cliffordIdeal ι q
      simpa [sub_zero] using hmem
    rw [map_sub, map_add, map_mul, map_mul, Algebra.smul_def, map_mul, map_one, mul_one,
      sub_eq_zero] at hzero
    change c.mk' (ι x) * c.mk' (ι y) + c.mk' (ι y) * c.mk' (ι x) =
      algMap (2 * q x y) * 1
    rw [mul_one]
    exact hzero
  · intro A _ _ _ _ _ φ hφ
    obtain ⟨Phi0, hPhi0_eq, hPhi0_uniq⟩ := hT A φ
    have hker : ∀ t ∈ OMA_mo_308982_proof.cliffordIdeal ι q, Phi0.toAlgHom t = 0 := by
      have hclosed_ker : IsClosed { t : T | Phi0.toAlgHom t = 0 } :=
        isClosed_singleton.preimage Phi0.continuous_toFun
      have hsub_ker : (AddSubgroup.closure (OMA_mo_308982_proof.cliffordGens ι q) : Set T) ⊆
          { t : T | Phi0.toAlgHom t = 0 } := by
        intro t ht
        refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ ht
        · rintro _ ⟨a, b, x, y, rfl⟩
          show Phi0.toAlgHom (a * (ι x * ι y + ι y * ι x - (2 * q x y) • (1 : T)) * b) = 0
          rw [map_mul, map_mul, map_sub, map_add, map_mul, map_mul,
            Algebra.smul_def, map_mul, Phi0.toAlgHom.commutes, map_one, ← Algebra.smul_def,
            hPhi0_eq x, hPhi0_eq y, hφ x y, sub_self, mul_zero, zero_mul]
        · simp
        · intro u v _ _ hu hv
          show Phi0.toAlgHom (u + v) = 0
          rw [map_add, hu, hv, add_zero]
        · intro u _ hu
          show Phi0.toAlgHom (-u) = 0
          rw [map_neg, hu, neg_zero]
      exact closure_minimal hsub_ker hclosed_ker
    have hlift_ring : ∃ f : c.Quotient →+* A, ∀ t : T, f (c.mk' t) = Phi0.toAlgHom t := by
      refine ⟨c.lift Phi0.toAlgHom.toRingHom ?_, fun t => rfl⟩
      intro x y hxy
      have h0 : Phi0.toAlgHom (x - y) = 0 := hker (x - y) hxy
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    obtain ⟨f, hf⟩ := hlift_ring
    let Φ_alg : c.Quotient →ₐ[ℝ] A := {
      toRingHom := f
      commutes' := fun r => by
        change f (c.mk' (algebraMap ℝ T r)) = algebraMap ℝ A r
        rw [hf, Phi0.toAlgHom.commutes]
    }
    have hΦ_cont : Continuous Φ_alg := by
      rw [hqmap.continuous_iff]
      have : (Φ_alg : c.Quotient → A) ∘ (c.mk' : T → c.Quotient) = Phi0.toAlgHom := by
        funext t
        exact hf t
      rw [this]
      exact Phi0.continuous_toFun
    let Φ : OMA.S_mo_308982.ContAlgHom c.Quotient A := ⟨Φ_alg, hΦ_cont⟩
    refine ⟨Φ, ?_, ?_⟩
    · intro v
      change f (c.mk' (ι v)) = φ v
      rw [hf, hPhi0_eq]
    · intro Ψ hΨ
      let Ψ_comp : OMA.S_mo_308982.ContAlgHom T A :=
        ⟨Ψ.toAlgHom.comp mkAlg, Ψ.continuous_toFun.comp continuous_quot_mk⟩
      have hΨ_eq : Ψ_comp = Phi0 := hPhi0_uniq Ψ_comp (fun v => hΨ v)
      cases Ψ with
      | mk Ψ_alg Ψ_cont =>
        have halg : Ψ_alg = Φ_alg := by
          ext x
          refine Quotient.inductionOn' x fun t => ?_
          have ht := congrArg (fun g : OMA.S_mo_308982.ContAlgHom T A => g.toAlgHom t) hΨ_eq
          exact ht.trans (hf t).symm
        subst halg
        rfl
