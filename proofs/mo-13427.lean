import OMAStatements.S_mo_13427
import Mathlib.Algebra.MonoidAlgebra.Basic

open OMA.S_mo_13427

private noncomputable def phi {A : Type} (L : FreeMonoid A → ℝ) :
    MonoidAlgebra ℝ (FreeMonoid A) →ₗ[ℝ] (FreeMonoid A × FreeMonoid A → ℝ) where
  toFun f p := f.coeff.sum fun x r => r * L (p.1 * x * p.2)
  map_add' f g := by
    ext p
    simp [MonoidAlgebra.coeff_add, Finsupp.sum_add_index', add_mul]
  map_smul' c f := by
    ext p
    simp [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index', mul_assoc, Finsupp.mul_sum]

private lemma phi_single {A : Type} (L : FreeMonoid A → ℝ) (x : FreeMonoid A) (r : ℝ) :
    phi L (MonoidAlgebra.single x r) = r • contextVec L x := by
  ext p
  simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, contextVec, MonoidAlgebra.coeff_single,
    Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.sum_single_index (zero_mul _)]

private lemma phi_single_mul {A : Type} (L : FreeMonoid A → ℝ) (w : FreeMonoid A) (r : ℝ)
    (f : MonoidAlgebra ℝ (FreeMonoid A)) (p : FreeMonoid A × FreeMonoid A) :
    phi L (MonoidAlgebra.single w r * f) p = r * phi L f (p.1 * w, p.2) := by
  induction f using MonoidAlgebra.induction_on with
  | of x =>
    have h1 : MonoidAlgebra.single w r * MonoidAlgebra.of ℝ (FreeMonoid A) x =
        MonoidAlgebra.single (w * x) r := by
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    rw [h1, phi_single, MonoidAlgebra.of_apply, phi_single]
    simp [contextVec, mul_assoc]
  | add f g hf hg =>
    rw [mul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hf, hg, mul_add]
  | smul c f hf =>
    rw [mul_smul_comm, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, hf]
    simp [smul_eq_mul]; ring

private lemma phi_mul_single {A : Type} (L : FreeMonoid A → ℝ) (f : MonoidAlgebra ℝ (FreeMonoid A))
    (w : FreeMonoid A) (r : ℝ) (p : FreeMonoid A × FreeMonoid A) :
    phi L (f * MonoidAlgebra.single w r) p = r * phi L f (p.1, w * p.2) := by
  induction f using MonoidAlgebra.induction_on with
  | of x =>
    have h1 : MonoidAlgebra.of ℝ (FreeMonoid A) x * MonoidAlgebra.single w r =
        MonoidAlgebra.single (x * w) r := by
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    rw [h1, phi_single, MonoidAlgebra.of_apply, phi_single]
    simp [contextVec, mul_assoc]
  | add f g hf hg =>
    rw [add_mul, map_add, map_add, Pi.add_apply, Pi.add_apply, hf, hg, mul_add]
  | smul c f hf =>
    rw [smul_mul_assoc, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, hf]
    simp [smul_eq_mul]; ring

private lemma phi_mul_eq_zero_of_right {A : Type} (L : FreeMonoid A → ℝ)
    (a b : MonoidAlgebra ℝ (FreeMonoid A)) (hb : phi L b = 0) :
    phi L (a * b) = 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of w =>
    ext p
    rw [MonoidAlgebra.of_apply, phi_single_mul, hb]
    simp
  | add a₁ a₂ h₁ h₂ =>
    rw [add_mul, map_add, h₁, h₂, add_zero]
  | smul c a h =>
    rw [smul_mul_assoc, map_smul, h, smul_zero]

private lemma phi_mul_eq_zero_of_left {A : Type} (L : FreeMonoid A → ℝ)
    (a b : MonoidAlgebra ℝ (FreeMonoid A)) (ha : phi L a = 0) :
    phi L (a * b) = 0 := by
  induction b using MonoidAlgebra.induction_on with
  | of w =>
    ext p
    rw [MonoidAlgebra.of_apply, phi_mul_single, ha]
    simp
  | add b₁ b₂ h₁ h₂ =>
    rw [mul_add, map_add, h₁, h₂, add_zero]
  | smul c b h =>
    rw [mul_smul_comm, map_smul, h, smul_zero]

private lemma range_phi_eq {A : Type} (L : FreeMonoid A → ℝ) :
    LinearMap.range (phi L) = contextSpace L := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    induction f using MonoidAlgebra.induction_on with
    | of x =>
      rw [MonoidAlgebra.of_apply, phi_single, one_smul]
      exact Submodule.subset_span ⟨x, rfl⟩
    | add f g hf hg =>
      rw [map_add]
      exact Submodule.add_mem _ hf hg
    | smul c f hf =>
      rw [map_smul]
      exact Submodule.smul_mem _ c hf
  · rw [contextSpace, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    refine ⟨MonoidAlgebra.single x 1, ?_⟩
    rw [phi_single, one_smul]

theorem OMA.solution : type_of% @OMA.S_mo_13427.main := by
  intro A L
  have hmem : ∀ u : contextSpace L, ∃ a : MonoidAlgebra ℝ (FreeMonoid A), phi L a = u.1 := by
    intro u
    have hu : u.1 ∈ LinearMap.range (phi L) := (range_phi_eq L).symm ▸ u.2
    exact hu
  let pre (u : contextSpace L) : MonoidAlgebra ℝ (FreeMonoid A) := (hmem u).choose
  have hpre (u : contextSpace L) : phi L (pre u) = u.1 := (hmem u).choose_spec
  have hwd : ∀ a₁ a₂ b₁ b₂ : MonoidAlgebra ℝ (FreeMonoid A),
      phi L a₁ = phi L a₂ → phi L b₁ = phi L b₂ → phi L (a₁ * b₁) = phi L (a₂ * b₂) := by
    intro a₁ a₂ b₁ b₂ ha hb
    have h1 : phi L ((a₁ - a₂) * b₁) = 0 :=
      phi_mul_eq_zero_of_left L _ _ (by rw [map_sub, ha, sub_self])
    have h2 : phi L (a₂ * (b₁ - b₂)) = 0 :=
      phi_mul_eq_zero_of_right L _ _ (by rw [map_sub, hb, sub_self])
    have h3 : phi L (a₁ * b₁) - phi L (a₂ * b₁) = 0 := by
      rwa [sub_mul, map_sub] at h1
    have h4 : phi L (a₂ * b₁) - phi L (a₂ * b₂) = 0 := by
      rwa [mul_sub, map_sub] at h2
    exact (sub_eq_zero.mp h3).trans (sub_eq_zero.mp h4)
  have hmul_mem (a b : MonoidAlgebra ℝ (FreeMonoid A)) : phi L (a * b) ∈ contextSpace L :=
    range_phi_eq L ▸ ⟨a * b, rfl⟩
  let mulFun (u v : contextSpace L) : contextSpace L :=
    ⟨phi L (pre u * pre v), hmul_mem _ _⟩
  have hmul_eq (u v : contextSpace L) (a b : MonoidAlgebra ℝ (FreeMonoid A))
      (ha : phi L a = u.1) (hb : phi L b = v.1) :
      (mulFun u v).1 = phi L (a * b) :=
    hwd _ _ _ _ ((hpre u).trans ha.symm) ((hpre v).trans hb.symm)
  let mul : contextSpace L →ₗ[ℝ] contextSpace L →ₗ[ℝ] contextSpace L :=
    { toFun := fun u =>
        { toFun := fun v => mulFun u v
          map_add' := fun v₁ v₂ => Subtype.ext <| by
            rw [hmul_eq u (v₁ + v₂) (pre u) (pre v₁ + pre v₂) (hpre u)
              (by rw [map_add, hpre, hpre]; rfl)]
            rw [mul_add, map_add]; rfl
          map_smul' := fun c v => Subtype.ext <| by
            rw [hmul_eq u (c • v) (pre u) (c • pre v) (hpre u)
              (by rw [map_smul, hpre]; rfl)]
            rw [mul_smul_comm, map_smul]; rfl }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => Subtype.ext <| by
        change (mulFun (u₁ + u₂) v).1 = (mulFun u₁ v).1 + (mulFun u₂ v).1
        rw [hmul_eq (u₁ + u₂) v (pre u₁ + pre u₂) (pre v)
          (by rw [map_add, hpre, hpre]; rfl) (hpre v)]
        rw [add_mul, map_add]
      map_smul' := fun c u => LinearMap.ext fun v => Subtype.ext <| by
        change (mulFun (c • u) v).1 = c • (mulFun u v).1
        rw [hmul_eq (c • u) v (c • pre u) (pre v)
          (by rw [map_smul, hpre]; rfl) (hpre v)]
        rw [smul_mul_assoc, map_smul] }
  refine ⟨mul, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    apply Subtype.ext
    change (mulFun (contextVecMem L x) (contextVecMem L y)).1 = contextVec L (x * y)
    rw [hmul_eq _ _ (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)
      (by rw [phi_single, one_smul]; rfl) (by rw [phi_single, one_smul]; rfl)]
    rw [MonoidAlgebra.single_mul_single, one_mul, phi_single, one_smul]
  · intro u v w
    apply Subtype.ext
    change (mulFun (mulFun u v) w).1 = (mulFun u (mulFun v w)).1
    rw [hmul_eq (mulFun u v) w (pre u * pre v) (pre w) rfl (hpre w),
        hmul_eq u (mulFun v w) (pre u) (pre v * pre w) (hpre u) rfl, mul_assoc]
  · intro u
    apply Subtype.ext
    change (mulFun (contextVecMem L 1) u).1 = u.1
    rw [hmul_eq _ u (MonoidAlgebra.single 1 1) (pre u)
      (by rw [phi_single, one_smul]; rfl) (hpre u)]
    have h1 : (MonoidAlgebra.single (1 : FreeMonoid A) (1 : ℝ)) = 1 := rfl
    rw [h1, one_mul, hpre]
  · intro u
    apply Subtype.ext
    change (mulFun u (contextVecMem L 1)).1 = u.1
    rw [hmul_eq u _ (pre u) (MonoidAlgebra.single 1 1)
      (hpre u) (by rw [phi_single, one_smul]; rfl)]
    have h1 : (MonoidAlgebra.single (1 : FreeMonoid A) (1 : ℝ)) = 1 := rfl
    rw [h1, mul_one, hpre]
  · intro mul' hmul'
    have hstep : ∀ (x : FreeMonoid A) (w : contextSpace L),
        mul' (contextVecMem L x) w = mul (contextVecMem L x) w := by
      intro x ⟨w, hw⟩
      induction hw using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨y, rfl⟩
        exact (hmul'.1 x y).trans <| by
          apply Subtype.ext
          change contextVec L (x * y) = (mulFun (contextVecMem L x) (contextVecMem L y)).1
          rw [hmul_eq _ _ (MonoidAlgebra.single x 1) (MonoidAlgebra.single y 1)
            (by rw [phi_single, one_smul]; rfl) (by rw [phi_single, one_smul]; rfl)]
          rw [MonoidAlgebra.single_mul_single, one_mul, phi_single, one_smul]
      | zero =>
        change mul' (contextVecMem L x) 0 = mul (contextVecMem L x) 0
        rw [map_zero, map_zero]
      | add a b ha hb iha ihb =>
        change mul' (contextVecMem L x) (⟨a, ha⟩ + ⟨b, hb⟩) =
          mul (contextVecMem L x) (⟨a, ha⟩ + ⟨b, hb⟩)
        rw [map_add, map_add, iha, ihb]
      | smul c a ha iha =>
        change mul' (contextVecMem L x) (c • ⟨a, ha⟩) =
          mul (contextVecMem L x) (c • ⟨a, ha⟩)
        rw [map_smul, map_smul, iha]
    have hgen : ∀ u v : contextSpace L, mul' u v = mul u v := by
      intro ⟨u, hu⟩ v
      induction hu using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨x, rfl⟩
        exact hstep x v
      | zero =>
        change mul' 0 v = mul 0 v
        rw [map_zero, map_zero]
      | add a b ha hb iha ihb =>
        change mul' (⟨a, ha⟩ + ⟨b, hb⟩) v = mul (⟨a, ha⟩ + ⟨b, hb⟩) v
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, iha, ihb]
      | smul c a ha iha =>
        change mul' (c • ⟨a, ha⟩) v = mul (c • ⟨a, ha⟩) v
        rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, iha]
    exact LinearMap.ext fun u => LinearMap.ext fun v => hgen u v
