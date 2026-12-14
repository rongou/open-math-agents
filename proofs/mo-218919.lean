import OMAStatements.S_mo_218919
import Mathlib

open Matrix Topology Filter
open OMA.S_mo_218919

private abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
private abbrev SLMat (r : ℕ) := SpecialLinearGroup (Fin r) ℂ

private lemma gram_mul {r : ℕ} (a b : Mat r) :
    (a * b)ᵀ * (a * b) = bᵀ * (aᵀ * a) * b := by
  simp only [transpose_mul, Matrix.mul_assoc]

/-- Diagonalize the symmetric form by a change of basis and take square roots
of its diagonal entries. -/
private lemma gram_factor {r : ℕ} (S : Mat r) (hS : Sᵀ = S) :
    ∃ g : Mat r, gᵀ * g = S := by
  classical
  let B := S.toBilin'
  let : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  have hB : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hS
  have hr : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
  have hbasis := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    (LinearMap.BilinForm.isSymm_iff.mp hB)
  rw [hr] at hbasis
  obtain ⟨b, hb⟩ := hbasis
  let c := Pi.basisFun ℂ (Fin r)
  let d : Fin r → ℂ := fun i => B (b i) (b i)
  have hdiag : B.toMatrix b = diagonal d := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    by_cases hij : i = j
    · subst j
      simp [d]
    · rw [diagonal_apply_ne _ hij, hb hij]
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (d i) zero_lt_two
  let R : Mat r := diagonal z
  have hR : Rᵀ * R = diagonal d := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    simpa only [pow_two] using hz i
  have hc : B.toMatrix c = S := by
    simp [B, c, LinearMap.BilinForm.toMatrix_basisFun]
  have hchange : (b.toMatrix c)ᵀ * B.toMatrix b * b.toMatrix c = B.toMatrix c :=
    LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c B
  exact ⟨R * b.toMatrix c, by rw [gram_mul, hR, ← hdiag, hchange, hc]⟩

private lemma det_of_gram {r : ℕ} {a : Mat r} (h : (aᵀ * a).det = 1) :
    a.det = 1 ∨ a.det = -1 := by
  apply mul_self_eq_one_iff.mp
  simpa only [det_mul, det_transpose] using h

/-- A reflection changes the sign of the determinant while preserving the Gram matrix. -/
private lemma gram_factor_sl {r : ℕ} (S : SymDetOne r) :
    ∃ g : SLMat r, (g : Mat r)ᵀ * g = S.val := by
  classical
  obtain ⟨a, ha⟩ := gram_factor S.val S.property.1
  rcases det_of_gram (ha ▸ S.property.2) with hd | hd
  · exact ⟨⟨a, hd⟩, ha⟩
  cases isEmpty_or_nonempty (Fin r) with
  | inl he =>
    let := he
    exact ⟨⟨a, det_isEmpty⟩, ha⟩
  | inr hn =>
    let i : Fin r := Classical.choice hn
    let d : Fin r → ℂ := Function.update (fun _ => 1) i (-1)
    let T : Mat r := diagonal d
    have hT : Tᵀ * T = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      ext j k
      by_cases hjk : j = k
      · subst k
        by_cases hji : j = i <;> simp [d, Function.update_apply, hji]
      · simp [diagonal_apply_ne _ hjk, one_apply_ne hjk]
    have hTd : T.det = -1 := by
      simp [T, d, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    refine ⟨⟨T * a, by simp [det_mul, hTd, hd]⟩, ?_⟩
    change (T * a)ᵀ * (T * a) = S.val
    rw [gram_mul, hT, Matrix.mul_one, ha]

private def gram {r : ℕ} (g : SLMat r) : SymDetOne r :=
  ⟨(g : Mat r)ᵀ * g, isSymm_transpose_mul_self _, by
    simp [det_mul, det_transpose, g.prop]⟩

private lemma gram_continuous (r : ℕ) : Continuous (gram (r := r)) := by
  exact (show Continuous (fun g : SLMat r => (g : Mat r)ᵀ * g) by fun_prop).subtype_mk _

private lemma gram_eq_iff {r : ℕ} (g h : SLMat r) :
    gram g = gram h ↔ MulAction.orbitRel (SO r) (SLMat r) g h := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · intro he
    have hm : (g : Mat r)ᵀ * g = (h : Mat r)ᵀ * h := congrArg Subtype.val he
    let k : SLMat r := g * h⁻¹
    have hk : k ∈ SO r := by
      change ((g : Mat r) * (↑(h⁻¹) : Mat r))ᵀ *
        ((g : Mat r) * (↑(h⁻¹) : Mat r)) = 1
      rw [gram_mul, hm, ← gram_mul]
      change (↑(h * h⁻¹) : Mat r)ᵀ * (↑(h * h⁻¹) : Mat r) = 1
      simp
    refine ⟨⟨k, hk⟩, ?_⟩
    change (g * h⁻¹) * h = g
    simp [mul_assoc]
  · rintro ⟨k, rfl⟩
    have hk : (↑(k.val) : Mat r)ᵀ * (↑(k.val) : Mat r) = 1 := k.property
    apply Subtype.ext
    change ((↑(k.val) : Mat r) * (h : Mat r))ᵀ * ((↑(k.val) : Mat r) * (h : Mat r)) =
      (h : Mat r)ᵀ * h
    rw [gram_mul, hk, Matrix.mul_one]

open scoped Matrix.Norms.Operator in
/-- Squaring has derivative twice the identity at the identity matrix.
The local square root commutes with transpose by uniqueness. -/
private lemma local_gram_factor (r : ℕ) :
    ∃ R : Mat r → Mat r, ContinuousAt R 1 ∧ R 1 = 1 ∧
      ∀ᶠ S in 𝓝 (1 : Mat r), Sᵀ = S → S.det = 1 →
        (R S)ᵀ * R S = S ∧ (R S).det = 1 := by
  let f : Mat r → Mat r := fun a => a * a
  let d : Mat r ≃L[ℂ] Mat r :=
    (LinearEquiv.smulOfNeZero ℂ (Mat r) 2 (by norm_num)).toContinuousLinearEquiv
  have hf : HasStrictFDerivAt f (d : Mat r →L[ℂ] Mat r) 1 := by
    let I := ContinuousLinearMap.id ℂ (Mat r)
    have hd : (d : Mat r →L[ℂ] Mat r) =
        (1 : Mat r) • I + MulOpposite.op (1 : Mat r) • I := by
      ext1 a
      change (2 : ℂ) • a = 1 * a + a * 1
      simp [two_smul]
    rw [hd]
    exact (hasStrictFDerivAt_id (𝕜 := ℂ) (1 : Mat r)).mul'
      (hasStrictFDerivAt_id (𝕜 := ℂ) (1 : Mat r))
  have hf1 : f 1 = 1 := one_mul 1
  let R := hf.localInverse f d 1
  have hR1 : R 1 = 1 := by simpa only [hf1] using hf.localInverse_apply_image
  have hRcont : ContinuousAt R 1 := by
    rw [← hf1]
    exact hf.localInverse_continuousAt
  have hleft : ∀ᶠ a in 𝓝 (1 : Mat r), R (f a) = a := hf.eventually_left_inverse
  have htr : Tendsto (fun a : Mat r => aᵀ) (𝓝 (1 : Mat r)) (𝓝 1) := by
    have hc : Continuous (fun a : Mat r => aᵀ) := continuous_id.matrix_transpose
    have ht := (hc.continuousAt (x := (1 : Mat r))).tendsto
    rwa [transpose_one] at ht
  have hcomm : ∀ᶠ S in 𝓝 (1 : Mat r), (R Sᵀ)ᵀ = R S := by
    rw [← hf1]
    apply hf.localInverse_unique (g := fun a => (R aᵀ)ᵀ)
    filter_upwards [htr.eventually hleft] with a ha
    change R (f aᵀ) = aᵀ at ha
    rw [show (f a)ᵀ = f aᵀ by exact transpose_mul a a, ha, transpose_transpose]
  have hright : ∀ᶠ S in 𝓝 (1 : Mat r), R S * R S = S := by
    rw [← hf1]
    exact hf.eventually_right_inverse
  have hdet : ∀ᶠ S in 𝓝 (1 : Mat r), (R S).det ≠ -1 := by
    have hcont : Continuous (det : Mat r → ℂ) := continuous_id.matrix_det
    apply (hcont.continuousAt.comp hRcont).eventually_ne
    rw [Function.comp_apply, hR1, det_one]
    norm_num
  refine ⟨R, hRcont, hR1, ?_⟩
  filter_upwards [hcomm, hright, hdet] with S hc he hn hs hd
  rw [hs] at hc
  have hg : (R S)ᵀ * R S = S := by rw [hc, he]
  exact ⟨hg, (det_of_gram (by rw [hg, hd])).resolve_right hn⟩

private lemma gram_open (r : ℕ) : IsOpenMap (gram (r := r)) := by
  obtain ⟨R, hRcont, hR1, hR⟩ := local_gram_factor r
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨g, hg, rfl⟩
  let a : Mat r := g
  let b : Mat r := (↑(g⁻¹ : SLMat r) : Mat r)
  have hab : a * b = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have hba : b * a = 1 := congrArg Subtype.val (inv_mul_cancel g)
  let N : SymDetOne r → Mat r := fun S => bᵀ * S.val * b
  have hNcont : Continuous N := by
    unfold N
    fun_prop
  have hN1 : N (gram g) = 1 := by
    change bᵀ * (aᵀ * a) * b = 1
    rw [← gram_mul, hab, transpose_one, Matrix.one_mul]
  have hNtend : Tendsto N (𝓝 (gram g)) (𝓝 1) := by
    rw [← hN1]
    exact hNcont.continuousAt.tendsto
  let lift : SymDetOne r → Mat r := fun S => R (N S) * a
  have hlift : ContinuousAt lift (gram g) := by
    change ContinuousAt (fun S => R (N S) * a) (gram g)
    have hcomp : ContinuousAt (R ∘ N) (gram g) :=
      (show ContinuousAt R (N (gram g)) by rwa [hN1]).comp hNcont.continuousAt
    exact hcomp.mul continuousAt_const
  have hliftg : lift (gram g) = a := by
    change R (N (gram g)) * a = a
    rw [hN1, hR1, Matrix.one_mul]
  have hmem : ∀ᶠ S in 𝓝 (gram g), lift S ∈ V :=
    hlift.tendsto.eventually (hV.mem_nhds (hliftg.symm ▸ hg))
  filter_upwards [hNtend.eventually hR, hmem] with S hfac hSV
  have hsymm : (N S)ᵀ = N S := by
    simp only [N, transpose_mul, transpose_transpose, S.property.1, Matrix.mul_assoc]
  have hdet : (N S).det = 1 := by
    have hb : b.det = 1 := (g⁻¹).prop
    simp [N, det_mul, det_transpose, hb, S.property.2]
  obtain ⟨hgram, hRdet⟩ := hfac hsymm hdet
  have hd : (lift S).det = 1 := by
    change (R (N S) * a).det = 1
    have ha : a.det = 1 := g.prop
    simp [det_mul, hRdet, ha]
  refine ⟨⟨lift S, hd⟩, hSV, Subtype.ext ?_⟩
  change (R (N S) * a)ᵀ * (R (N S) * a) = S.val
  rw [gram_mul, hgram]
  calc
    aᵀ * N S * a = (b * a)ᵀ * S.val * (b * a) := by
      simp only [N, transpose_mul, Matrix.mul_assoc]
    _ = S.val := by simp [hba]

theorem OMA.solution : type_of% @OMA.S_mo_218919.main := by
  classical
  intro r
  let q : SLMat r → Orbits r := Quotient.mk _
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  let F : Orbits r → SymDetOne r :=
    Quotient.lift gram fun g h hgh => (gram_eq_iff g h).mpr hgh
  have hinj : Function.Injective F := by
    intro x y he
    obtain ⟨g, rfl⟩ := hq.surjective x
    obtain ⟨h, rfl⟩ := hq.surjective y
    exact Quotient.sound ((gram_eq_iff g h).mp he)
  have hsurj : Function.Surjective F := by
    intro S
    obtain ⟨g, hg⟩ := gram_factor_sl S
    exact ⟨q g, Subtype.ext hg⟩
  have hcont : Continuous F := (gram_continuous r).quotient_lift _
  have hopen : IsOpenMap F := by
    intro U hU
    have he : F '' U = gram '' (q ⁻¹' U) := by
      calc
        F '' U = F '' (q '' (q ⁻¹' U)) := by rw [hq.surjective.image_preimage]
        _ = gram '' (q ⁻¹' U) := by
          rw [Set.image_image]
          rfl
    rw [he]
    exact gram_open r _ (hU.preimage hq.continuous)
  exact ⟨(Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen,
    fun _ => rfl⟩
