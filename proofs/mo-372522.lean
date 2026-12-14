import OMAStatements.S_mo_372522

noncomputable section
open MeasureTheory Module Matrix
open scoped Kronecker

namespace OMA.Helper
open OMA.S_mo_372522

variable {G : Type} [Group G]

lemma diffRow_mem_space (f : G → ℂ) (h : G) : diffRow f h ∈ space f :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨h, rfl⟩)

lemma one_mem_space (f : G → ℂ) : (1 : G → ℂ) ∈ space f :=
  Submodule.mem_sup_right (Submodule.subset_span rfl)

def contSub [TopologicalSpace G] : Submodule ℂ (G → ℂ) where
  carrier := {v | Continuous v}
  add_mem' ha hb := ha.add hb
  zero_mem' := continuous_const
  smul_mem' _ _ hv := continuous_const.mul hv

lemma space_le_cont [TopologicalSpace G] [IsTopologicalGroup G] (f : G → ℂ) (hf : Continuous f) :
    space f ≤ contSub := by
  apply sup_le
  · rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    show Continuous (diffRow f h)
    exact (hf.comp (continuous_id.mul continuous_const)).sub hf
  · rw [Submodule.span_le]
    rintro _ rfl
    show Continuous (1 : G → ℂ)
    exact continuous_const

lemma point_apply (f : G → ℂ) (g : G) (v : space f) : point f g v = (v : G → ℂ) g := rfl

lemma evals_top (f : G → ℂ) [FiniteDimensional ℂ (space f)] :
    Submodule.span ℂ (Set.range (point f)) = ⊤ := by
  have h1 : (Submodule.span ℂ (Set.range (point f))).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_dualCoannihilator] at hv
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext g
    exact hv _ (Submodule.subset_span ⟨g, rfl⟩)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
    (W := Submodule.span ℂ (Set.range (point f))), h1, Submodule.dualAnnihilator_bot]

lemma grid_exists (f : G → ℂ) [FiniteDimensional ℂ (space f)] :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (x : I → G) (h : J → G), grid f x h := by
  obtain ⟨κ, a, -, ha1, ha2⟩ := exists_linearIndependent' ℂ (point f)
  have : Finite κ := ha2.finite
  obtain ⟨κ', b, -, hb1, hb2⟩ := exists_linearIndependent' ℂ (diffRow f)
  let v : κ' → space f := fun k => ⟨diffRow f (b k), diffRow_mem_space f (b k)⟩
  have hv : LinearIndependent ℂ v := LinearIndependent.of_comp (space f).subtype hb2
  have : Finite κ' := hv.finite
  refine ⟨κ, κ', Fintype.ofFinite _, Fintype.ofFinite _, a, b, hb1, ?_⟩
  rw [ha1, evals_top]

lemma main_part [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (f : G → ℂ) (hf : Continuous f)
    {I J : Type} [Fintype I] [Fintype J] (x : I → G) (h : J → G) (hg : grid f x h) :
    (∃ w, weights f x h w) ∧ ∀ w, weights f x h w → (∫ g, f g ∂μ) = ∑ a, w a * f (x a) := by
  have hint : ∀ v : G → ℂ, Continuous v → Integrable v μ := fun v hv =>
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  constructor
  · let ψ : Dual ℂ (space f) :=
      { toFun := fun v => ∫ g, (v : G → ℂ) g⁻¹ ∂μ
        map_add' := fun v w => by
          have hv : Continuous (v : G → ℂ) := space_le_cont f hf v.2
          have hw : Continuous (w : G → ℂ) := space_le_cont f hf w.2
          simp only [Submodule.coe_add, Pi.add_apply]
          exact integral_add (hint _ (hv.comp continuous_inv)) (hint _ (hw.comp continuous_inv))
        map_smul' := fun c v => by
          simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          exact integral_const_mul c _ }
    have hψ : ψ ∈ Submodule.span ℂ (Set.range (point f ∘ x)) := by rw [hg.2]; trivial
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hψ
    have hev : ∀ v : space f, ∑ a, w a * (v : G → ℂ) (x a) = ∫ g, (v : G → ℂ) g⁻¹ ∂μ := by
      intro v
      change _ = ψ v
      rw [← hw, LinearMap.sum_apply]
      rfl
    refine ⟨w, ?_, ?_⟩
    · have e := hev ⟨1, one_mem_space f⟩
      simpa using e
    · intro j
      have e := hev ⟨diffRow f (h j), diffRow_mem_space f _⟩
      have e2 : ∫ g, (diffRow f (h j)) g⁻¹ ∂μ = ∫ g, (f (g⁻¹ * h j) - f g⁻¹) ∂μ := rfl
      rw [e2, integral_sub (hint (fun g => f (g⁻¹ * h j))
          (hf.comp (continuous_inv.mul continuous_const)))
        (hint (fun g => f g⁻¹) (hf.comp continuous_inv))] at e
      have e3 := integral_mul_left_eq_self (μ := μ) (fun g => f g⁻¹) (h j)⁻¹
      simp only [_root_.mul_inv_rev, inv_inv] at e3
      rw [e3, sub_self] at e
      simpa [diffRow] using e
  · rintro w ⟨hw1, hw2⟩
    have key : ∀ h' : G, ∑ a, w a * (f (x a * h') - f (x a)) = 0 := by
      intro h'
      let Λ : (G → ℂ) →ₗ[ℂ] ℂ := ∑ a, w a • LinearMap.proj (x a)
      have hΛ : ∀ φ, Λ φ = ∑ a, w a * φ (x a) := by intro φ; simp [Λ]
      have hle : Submodule.span ℂ (Set.range (diffRow f ∘ h)) ≤ LinearMap.ker Λ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, hΛ]
        exact hw2 j
      have hmem : diffRow f h' ∈ Submodule.span ℂ (Set.range (diffRow f ∘ h)) := by
        rw [hg.1]; exact Submodule.subset_span ⟨h', rfl⟩
      have := hle hmem
      rw [LinearMap.mem_ker, hΛ] at this
      exact this
    have key2 : ∀ h' : G, ∑ a, w a * f (x a * h') = ∑ a, w a * f (x a) := by
      intro h'
      have := key h'
      simp only [mul_sub, Finset.sum_sub_distrib] at this
      exact sub_eq_zero.1 this
    have e1 : ∫ h', ∑ a, w a * f (x a * h') ∂μ = ∑ a, w a * f (x a) := by
      simp_rw [key2]; simp
    have e2 : ∫ h', ∑ a, w a * f (x a * h') ∂μ = ∑ a, w a * ∫ g, f g ∂μ := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_const_mul, integral_mul_left_eq_self]
      · intro a _
        exact (hint _ (hf.comp (continuous_const.mul continuous_id))).const_mul _
    rw [← e1, e2, ← Finset.sum_mul, hw1, one_mul]

lemma fd (d n : ℕ) (U : G →* Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Idx d) (Idx d) ℂ)
    (i j : Fin n → Idx d) :
    FiniteDimensional ℂ (space (fun g => entry X i j (U g))) := by
  let A : G → Matrix (Idx d) (Idx d) ℂ := fun g => U g ⊗ₖ (U g).map star
  let B : G → Matrix (Idx d) (Idx d) ℂ := fun g => (U g)ᴴ ⊗ₖ (U g)ᵀ
  have hAm : ∀ g h, A (g * h) = A g * A h := by
    intro g h
    simp only [A, map_mul]
    rw [← Matrix.mul_kronecker_mul]
    congr 1
    show (U g * U h).map (starRingEnd ℂ) = (U g).map (starRingEnd ℂ) * (U h).map (starRingEnd ℂ)
    exact Matrix.map_mul
  have hBm : ∀ g h, B (g * h) = B h * B g := by
    intro g h
    simp only [B, map_mul, conjTranspose_mul, transpose_mul, Matrix.mul_kronecker_mul]
  let F : Matrix (Idx d) (Idx d) ℂ → G → ℂ := fun Y g => ∏ k, (A g * Y * B g) (i k) (j k)
  let φ : (Fin n → Idx d × Idx d) → G → ℂ :=
    fun p g => ∏ k, (A g (i k) (p k).1 * B g (p k).2 (j k))
  have hentry : ∀ (Y : Matrix (Idx d) (Idx d) ℂ) (g : G) (a b : Idx d), (A g * Y * B g) a b
      = ∑ q : Idx d × Idx d, A g a q.1 * Y q.1 q.2 * B g q.2 b := by
    intro Y g a b
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type' (fun c e => A g a c * Y c e * B g e b)).symm
  have hF : ∀ Y, F Y ∈ Submodule.span ℂ (Set.range φ) := by
    intro Y
    have : F Y = ∑ p, (∏ k, Y (p k).1 (p k).2) • φ p := by
      funext g
      simp only [F, φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hentry]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      ring
    rw [this]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hf : ∀ h, (fun g => entry X i j (U (g * h))) = F (A h * X * B h) := by
    intro h
    funext g
    simp only [entry, F]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h1 := hAm g h
    have h2 := hBm g h
    simp only [A, B] at h1 h2
    rw [h1, h2]
    simp only [Matrix.mul_assoc]
    rfl
  have hf1 : (fun g => entry X i j (U g)) = F X := by
    have := hf 1
    simp only [mul_one] at this
    rw [this]
    simp [A, B]
  have hle : space (fun g => entry X i j (U g)) ≤
      Submodule.span ℂ (Set.range φ) ⊔ Submodule.span ℂ {1} := by
    apply sup_le_sup_right
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    have e : diffRow (fun g => entry X i j (U g)) h = F (A h * X * B h) - F X := by
      rw [← hf, ← hf1]; rfl
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (hF _) (hF _)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range φ)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range φ)
  exact Submodule.finiteDimensional_of_le hle

lemma cont [TopologicalSpace G] (d n : ℕ) (U : G →* Matrix (Fin d) (Fin d) ℂ) (hU : Continuous U)
    (X : Matrix (Idx d) (Idx d) ℂ) (i j : Fin n → Idx d) :
    Continuous (fun g => entry X i j (U g)) := by
  have hUc : ∀ a b, Continuous fun g => U g a b := fun a b => hU.matrix_elem a b
  have hA : Continuous fun g => U g ⊗ₖ (U g).map star := by
    refine continuous_pi fun p => continuous_pi fun q => ?_
    simp only [kroneckerMap_apply, map_apply]
    exact (hUc _ _).mul ((hUc _ _).star)
  have hB : Continuous fun g => (U g)ᴴ ⊗ₖ (U g)ᵀ := by
    refine continuous_pi fun p => continuous_pi fun q => ?_
    simp only [kroneckerMap_apply, conjTranspose_apply, transpose_apply]
    exact ((hUc _ _).star).mul (hUc _ _)
  exact continuous_finsetProd _ fun k _ =>
    ((hA.matrix_mul continuous_const).matrix_mul hB).matrix_elem _ _

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_372522.main := by
  intro G _ _ _ _ _ _ _ μ _ _ d n U hU X i j f
  have hf : Continuous f := OMA.Helper.cont d n U hU X i j
  have : FiniteDimensional ℂ (OMA.S_mo_372522.space f) := OMA.Helper.fd d n U X i j
  exact ⟨OMA.Helper.grid_exists f, fun I J _ _ x h hg => OMA.Helper.main_part μ f hf x h hg⟩
