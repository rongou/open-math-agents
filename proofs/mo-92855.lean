import OMAStatements.S_mo_92855

open OMA.S_mo_92855

namespace OMA.P_mo_92855

theorem ct_pow {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    ∀ k : ℕ, k.Coprime (orderOf σ) → (σ ^ k).cycleType = σ.cycleType := by
  refine Equiv.Perm.cycle_induction_on
    (fun σ : Equiv.Perm α => ∀ k : ℕ, k.Coprime (orderOf σ) → (σ ^ k).cycleType = σ.cycleType)
    σ ?_ ?_ ?_
  · intro k _
    simp
  · intro σ hσ k hk
    rw [(hσ.pow_iff.mpr hk).cycleType, hσ.cycleType, Equiv.Perm.support_pow_coprime hk]
  · intro σ τ hd _ h1 h2 k hk
    rw [hd.orderOf] at hk
    rw [hd.commute.mul_pow, (hd.pow_disjoint_pow k k).cycleType_mul, hd.cycleType_mul,
      h1 k (Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left _ _) hk),
      h2 k (Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_right _ _) hk)]

theorem eig_pow {V : Type*} [AddCommGroup V] [Module ℂ V] (g : Module.End ℂ V) (μ : ℂ) (v : V)
    (hv : g v = μ • v) : ∀ k : ℕ, (g ^ k) v = μ ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (g ^ (k + 1)) v = (g ^ k) (g v) := by rw [pow_succ]; rfl
    rw [h1, hv, map_smul, ih, smul_smul, pow_succ, mul_comm]

theorem trace_formula {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (g : Module.End ℂ V) (m : ℕ) [NeZero m] (hg : g ^ m = 1) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) :
    ∃ d : Fin m → ℕ, ∀ k : ℕ, LinearMap.trace ℂ V (g ^ k) =
      ∑ j : Fin m, (d j : ℂ) * (ζ ^ (j : ℕ)) ^ k := by
  refine ⟨fun j => Module.finrank ℂ (Module.End.eigenspace g (ζ ^ (j : ℕ))), fun k => ?_⟩
  have hss : g.IsSemisimple := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ m - 1) ?_ ?_
    · exact (Polynomial.X_pow_sub_one_separable_iff.mpr
        (Nat.cast_ne_zero.mpr (NeZero.ne m))).squarefree
    · simp [hg]
  have htop : ⨆ j : Fin m, Module.End.eigenspace g (ζ ^ (j : ℕ)) = ⊤ := by
    rw [eq_top_iff, ← hss.iSup_eigenspace_eq_top]
    refine iSup_le fun μ => ?_
    intro v hv
    by_cases hv0 : v = 0
    · rw [hv0]; exact Submodule.zero_mem _
    · have hgv : g v = μ • v := Module.End.mem_eigenspace_iff.mp hv
      have h1 := eig_pow g μ v hgv m
      rw [hg] at h1
      have hμ : μ ^ m = 1 := by
        have h2 : (μ ^ m - 1) • v = 0 := by rw [sub_smul, ← h1]; simp
        rcases smul_eq_zero.mp h2 with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hv0
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
      exact Submodule.mem_iSup_of_mem (⟨i, hi⟩ : Fin m) hv
  have hinj : Function.Injective (fun j : Fin m => ζ ^ (j : ℕ)) := by
    intro a b hab
    exact Fin.ext (hζ.pow_inj a.2 b.2 hab)
  have hind : iSupIndep (fun j : Fin m => Module.End.eigenspace g (ζ ^ (j : ℕ))) :=
    (Module.End.eigenspaces_iSupIndep g).comp hinj
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  have hmaps : ∀ j : Fin m, Set.MapsTo (g ^ k) (Module.End.eigenspace g (ζ ^ (j : ℕ)))
      (Module.End.eigenspace g (ζ ^ (j : ℕ))) := by
    intro j v hv
    have h3 := eig_pow g _ v (Module.End.mem_eigenspace_iff.mp hv) k
    show (g ^ k) v ∈ Module.End.eigenspace g (ζ ^ (j : ℕ))
    rw [h3]
    exact Submodule.smul_mem _ _ hv
  rw [LinearMap.trace_eq_sum_trace_restrict hint hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hres : (g ^ k).restrict (hmaps j) = ((ζ ^ (j : ℕ)) ^ k) • LinearMap.id := by
    ext v
    have h4 := eig_pow g _ (v : V) (Module.End.mem_eigenspace_iff.mp v.2) k
    show (g ^ k) (v : V) = ((ζ ^ (j : ℕ)) ^ k) • (v : V)
    exact h4
  show LinearMap.trace ℂ _ ((g ^ k).restrict (hmaps j)) =
    (Module.finrank ℂ (Module.End.eigenspace g (ζ ^ (j : ℕ))) : ℂ) * (ζ ^ (j : ℕ)) ^ k
  rw [hres, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

theorem trace_int {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (g : Module.End ℂ V) (m : ℕ) (hm : 0 < m) (hg : g ^ m = 1)
    (hk : ∀ k : ℕ, k.Coprime m → LinearMap.trace ℂ V (g ^ k) = LinearMap.trace ℂ V g) :
    ∃ z : ℤ, (z : ℂ) = LinearMap.trace ℂ V g := by
  have hnz : NeZero m := ⟨hm.ne'⟩
  have hcyc : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hfd : FiniteDimensional ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.finiteDimensional (S := {m}) (K := ℚ) (C := CyclotomicField m ℚ)
  have hgal : IsGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isGalois (S := {m}) (K := ℚ) (L := CyclotomicField m ℚ)
  obtain ⟨ζK, hζK⟩ : ∃ z : CyclotomicField m ℚ, IsPrimitiveRoot z m :=
    ⟨_, IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)⟩
  obtain ⟨φ⟩ : Nonempty (CyclotomicField m ℚ →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  have hinjφ : Function.Injective φ := φ.toRingHom.injective
  have hζ : IsPrimitiveRoot (φ ζK) m := hζK.map_of_injective hinjφ
  obtain ⟨d, hF⟩ := trace_formula g m hg (φ ζK) hζ
  have hφs : ∀ k : ℕ, φ (∑ j : Fin m, (d j : CyclotomicField m ℚ) * (ζK ^ (j : ℕ)) ^ k) =
      LinearMap.trace ℂ V (g ^ k) := by
    intro k
    rw [hF k]
    simp only [map_sum, map_mul, map_natCast, map_pow]
  have hfix : (∑ j : Fin m, (d j : CyclotomicField m ℚ) * ζK ^ (j : ℕ)) ∈
      Set.range (algebraMap ℚ (CyclotomicField m ℚ)) := by
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro τ
    have hτ1 : (τ ζK) ^ m = 1 := by rw [← map_pow, hζK.pow_eq_one, map_one]
    obtain ⟨i, hi, hiζ⟩ := hζK.eq_pow_of_pow_eq_one hτ1
    have hprim : IsPrimitiveRoot (ζK ^ i) m := by
      rw [hiζ]; exact hζK.map_of_injective τ.injective
    have hcop : i.Coprime m := (hζK.pow_iff_coprime hm i).mp hprim
    apply hinjφ
    have e1 : τ (∑ j : Fin m, (d j : CyclotomicField m ℚ) * ζK ^ (j : ℕ)) =
        ∑ j : Fin m, (d j : CyclotomicField m ℚ) * (ζK ^ (j : ℕ)) ^ i := by
      simp only [map_sum, map_mul, map_natCast, map_pow, ← hiζ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_right_comm]
    rw [e1, hφs i, hk i hcop]
    have h1 := hφs 1
    simp only [pow_one] at h1
    exact h1.symm
  obtain ⟨q, hq⟩ := hfix
  have htq : LinearMap.trace ℂ V g = (q : ℂ) := by
    have h1 := hφs 1
    simp only [pow_one] at h1
    rw [← h1, ← hq]
    simp
  have hint : IsIntegral ℤ (LinearMap.trace ℂ V g) := by
    have h1 := hF 1
    simp only [pow_one] at h1
    rw [h1]
    refine IsIntegral.sum _ fun j _ => ?_
    exact (isIntegral_natCast (d j)).mul ((hζ.isIntegral hm).pow _)
  rw [htq] at hint
  have hq' : IsIntegral ℤ q := by
    have h5 : (q : ℂ) = algebraMap ℚ ℂ q := (eq_ratCast (algebraMap ℚ ℂ) q).symm
    rw [h5] at hint
    exact (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq'
  refine ⟨z, ?_⟩
  rw [htq, ← hz]
  simp

end OMA.P_mo_92855

theorem OMA.solution : type_of% @OMA.S_mo_92855.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n V _ _ _ ρ _
    have key : ∀ σ : Equiv.Perm (Fin n), ∃ z : ℤ, (z : ℂ) = ρ.character σ := by
      intro σ
      show ∃ z : ℤ, (z : ℂ) = LinearMap.trace ℂ V (ρ σ)
      refine OMA.P_mo_92855.trace_int (ρ σ) (orderOf σ) (orderOf_pos σ) ?_ ?_
      · rw [← map_pow, pow_orderOf_eq_one, map_one]
      · intro k hk
        obtain ⟨c, hc⟩ := isConj_iff.mp
          (Equiv.Perm.isConj_iff_cycleType_eq.mpr (OMA.P_mo_92855.ct_pow σ k hk))
        have h1 : ρ.character (c * σ ^ k * c⁻¹) = ρ.character (σ ^ k) := by
          rw [mul_assoc, Representation.char_mul_comm, inv_mul_cancel_right]
        rw [hc] at h1
        show LinearMap.trace ℂ V ((ρ σ) ^ k) = LinearMap.trace ℂ V (ρ σ)
        rw [← map_pow]
        exact h1.symm
    choose c hc using key
    refine ⟨c, hc, fun c' hc' => ?_⟩
    funext σ
    exact Int.cast_injective (α := ℂ) ((hc' σ).trans (hc σ).symm)
  · intro R _ n c A
    simp [immanant]
  · intro R _ n A
    constructor
    · rw [← Matrix.det_transpose, Matrix.det_apply']
      simp [immanant]
    · rw [← Matrix.permanent_transpose]
      simp [immanant, Matrix.permanent]
