import OMAStatements.S_mo_65899

open OMA.S_mo_65899
open scoped Manifold ContDiff
open Metric

namespace OMA.P_mo_65899

abbrev Q := Quaternion ℝ
abbrev U := sphere (0 : Q) 1
abbrev G := U × Circle

instance : Fact (Module.finrank ℝ Q = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

instance : ConnectedSpace U :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by rw [Quaternion.finrank_eq_four]; decide))
    0 zero_le_one)

instance : ConnectedSpace Circle :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide))
    0 zero_le_one)

instance : LieGroup (𝓡 3) ω U where
  contMDiff_mul := by
    apply ContMDiff.codRestrict_sphere
    have h : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, Q)) 𝓘(ℝ, Q) ω
        (fun p : Q × Q => p.1 * p.2) := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
    exact h.comp (ContMDiff.prodMap contMDiff_coe_sphere contMDiff_coe_sphere)
  contMDiff_inv := by
    apply ContMDiff.codRestrict_sphere
    have he (x : U) : ((x⁻¹ : U) : Q) = star (x : Q) := by
      rw [Metric.unitSphere.coe_inv, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self,
        mem_sphere_zero_iff_norm.mp x.property, mul_one, inv_one, one_smul]
    change ContMDiff _ _ _ (fun x : U => ((x⁻¹ : U) : Q))
    simp_rw [he]
    let f : Q →ₗ[ℝ] Q :=
      { toFun := star
        map_add' := star_add
        map_smul' := Quaternion.star_smul }
    exact f.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_coe_sphere

lemma norm_embed (c : Circle) : ‖((c : ℂ) : Q)‖ = 1 := by
  have h := Circle.normSq_coe c
  rw [Complex.normSq_apply] at h
  have hh := Quaternion.normSq_eq_norm_mul_self ((c : ℂ) : Q)
  simp [Quaternion.normSq_def', pow_two] at hh
  nlinarith [norm_nonneg ((c : ℂ) : Q)]

noncomputable def emb : Circle →* U where
  toFun c := ⟨(c : ℂ), mem_sphere_zero_iff_norm.mpr (norm_embed c)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' c d := Subtype.ext (by simp)

lemma veq {v w : V} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

noncomputable instance : MulAction G V where
  smul g v := WithLp.toLp 2 ((g.1 : Q) * v.fst * (emb g.2⁻¹ : Q), (g.2 : ℂ)^3 * v.snd)
  one_smul v := by
    apply veq
    · change (1 : Q) * v.fst * (emb (1 : Circle)⁻¹ : Q) = v.fst
      simp
    · change (1 : ℂ)^3 * v.snd = v.snd
      simp
  mul_smul g h v := by
    apply veq
    · change ((g.1 * h.1 : U) : Q) * v.fst * (emb (g.2 * h.2)⁻¹ : Q) =
        (g.1 : Q) * ((h.1 : Q) * v.fst * (emb h.2⁻¹ : Q)) * (emb g.2⁻¹ : Q)
      simp [mul_assoc]
    · change ((g.2 * h.2 : Circle) : ℂ)^3 * v.snd =
        (g.2 : ℂ)^3 * ((h.2 : ℂ)^3 * v.snd)
      simp [mul_pow, mul_assoc]

lemma norm_u (u : U) : ‖(u : Q)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property

noncomputable def isoQ (g : G) : Q ≃ₗᵢ[ℝ] Q where
  toLinearEquiv := ((unitSphereToUnits Q g.1).mulLeftLinearEquiv ℝ Q).trans
    ((unitSphereToUnits Q (emb g.2⁻¹)).mulRightLinearEquiv ℝ)
  norm_map' v := by simp [norm_mul, norm_u]

noncomputable def isoC (g : G) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := (Circle.toUnits (g.2^3)).mulLeftLinearEquiv ℝ ℂ
  norm_map' v := by simp [norm_mul, Circle.norm_coe]

abbrev base : V := WithLp.toLp 2 (1, 1)
noncomputable abbrev H : Subgroup G := MulAction.stabilizer G base

lemma memH (g : G) : g ∈ H ↔ g.1 = emb g.2 ∧ g.2^3 = 1 := by
  change (WithLp.toLp 2 ((g.1 : Q) * 1 * (emb g.2⁻¹ : Q), (g.2 : ℂ)^3 * 1) : V) = base ↔ _
  simp only [mul_one]
  constructor
  · intro h
    have hq : g.1 * (emb g.2)⁻¹ = 1 := by
      apply Subtype.ext
      have hh := congrArg WithLp.fst h
      change (g.1 : Q) * (emb g.2⁻¹ : Q) = 1 at hh
      simpa only [map_inv, Metric.unitSphere.coe_mul, Metric.unitSphere.coe_one] using hh
    exact ⟨mul_inv_eq_one.mp hq, Circle.coe_injective (by simpa using congrArg WithLp.snd h)⟩
  · rintro ⟨h, h'⟩
    apply veq
    · change (g.1 : Q) * (emb g.2⁻¹ : Q) = 1
      rw [h, map_inv, ← Metric.unitSphere.coe_mul, mul_inv_cancel, Metric.unitSphere.coe_one]
    · change (g.2 : ℂ)^3 = 1
      simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun c : Circle => (c : ℂ)) h'

lemma exponentH (g : G) (hg : g ∈ H) : g^3 = 1 := by
  obtain ⟨h,h'⟩ := (memH g).mp hg
  apply Prod.ext
  · change g.1^3 = 1
    rw [h, ← map_pow, h', map_one]
  · exact h'

noncomputable def c0 : Circle := ⟨⟨-1/2, Real.sqrt 3 / 2⟩, by
  change (⟨-1/2, Real.sqrt 3 / 2⟩ : ℂ) ∈ sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  dsimp
  nlinarith⟩

lemma c0_cube : c0^3 = 1 := by
  apply Circle.coe_injective
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h' : Real.sqrt 3 * Real.sqrt 3 = 3 := by nlinarith
  rw [Circle.coe_pow, Circle.coe_one]
  change (⟨-1/2, Real.sqrt 3 / 2⟩ : ℂ)^3 = 1
  have h'' : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h]
  apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> ring_nf <;> nlinarith

lemma c0_im : (c0 : ℂ).im ≠ 0 := by
  change Real.sqrt 3 / 2 ≠ 0
  positivity

noncomputable def witness : G := (emb c0, c0)
lemma witnessH : witness ∈ H := (memH witness).mpr ⟨rfl,c0_cube⟩

abbrev j : Q := ⟨0,0,1,0⟩
abbrev w : V := WithLp.toLp 2 (j,0)

lemma moved : witness • w ≠ w := by
  intro h
  have hq : (emb c0 : Q) * j * (emb c0 : Q)⁻¹ = j := by
    have hh := congrArg WithLp.fst h
    change (emb c0 : Q) * j * (emb c0⁻¹ : Q) = j at hh
    simpa only [map_inv, Metric.unitSphere.coe_inv] using hh
  have hn : (emb c0 : Q) ≠ 0 := ne_zero_of_mem_unit_sphere _
  have h' := congrArg (fun x : Q => x * (emb c0 : Q)) hq
  simp only [mul_assoc, inv_mul_cancel₀ hn, mul_one] at h'
  have hi := congrArg (fun x : Q => x.imK) h'
  change ((emb c0 : Q) * j).imK = (j * (emb c0 : Q)).imK at hi
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at hi
  simp [emb, j] at hi
  exact c0_im (by linarith)

lemma principal (v : V) (hv : v.fst ≠ 0) (hz : v.snd ≠ 0) :
    ∃ g : G, MulAction.stabilizer G v = H.map (MulAut.conj g).toMonoidHom := by
  let r : ℝ := ‖v.fst‖⁻¹
  have hr : r ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hv)
  let a : U := ⟨r • v.fst, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv))⟩
  let g : G := (a,1)
  refine ⟨g, ?_⟩
  rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  ext k
  simp only [MulAction.mem_stabilizer_iff]
  change (WithLp.toLp 2 ((k.1 : Q) * v.fst * (emb k.2⁻¹ : Q), (k.2 : ℂ)^3 * v.snd) : V) = v ↔ _
  have hg : g • base = WithLp.toLp 2 (r • v.fst, 1) := by
    apply veq
    · change (a : Q) * 1 * (emb (1 : Circle)⁻¹ : Q) = r • v.fst
      simp [a]
    · change (1 : ℂ)^3 * 1 = 1
      norm_num
  rw [hg]
  change _ ↔ (WithLp.toLp 2 ((k.1 : Q) * (r • v.fst) * (emb k.2⁻¹ : Q), (k.2 : ℂ)^3 * 1) : V) = _
  constructor <;> intro h <;> apply veq
  · have ha := congrArg WithLp.fst h
    change (k.1 : Q) * v.fst * (emb k.2⁻¹ : Q) = v.fst at ha
    change (k.1 : Q) * (r • v.fst) * (emb k.2⁻¹ : Q) = r • v.fst
    rw [mul_smul_comm, smul_mul_assoc, ha]
  · have ha := congrArg WithLp.snd h
    change (k.2 : ℂ)^3 * v.snd = v.snd at ha
    have he : (k.2 : ℂ)^3 = 1 := mul_right_cancel₀ hz (by simpa using ha)
    change (k.2 : ℂ)^3 * 1 = 1
    simp [he]
  · have ha := congrArg WithLp.fst h
    change (k.1 : Q) * (r • v.fst) * (emb k.2⁻¹ : Q) = r • v.fst at ha
    rw [mul_smul_comm, smul_mul_assoc] at ha
    exact smul_right_injective Q hr ha
  · have ha := congrArg WithLp.snd h
    change (k.2 : ℂ)^3 * 1 = 1 at ha
    change (k.2 : ℂ)^3 * v.snd = v.snd
    rw [mul_one] at ha
    rw [ha, one_mul]

end OMA.P_mo_65899

open OMA.P_mo_65899

theorem OMA.solution : type_of% @OMA.S_mo_65899.main := by
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · change Continuous (fun p : G × V => WithLp.toLp 2
      ((p.1.1 : Q) * p.2.fst * (emb p.1.2⁻¹ : Q), (p.1.2 : ℂ)^3 * p.2.snd))
    apply (WithLp.prod_continuous_toLp ..).comp
    apply Continuous.prodMk
    · apply Continuous.mul (by fun_prop)
      change Continuous (fun p : G × V => Quaternion.ofComplex (↑(p.1.2⁻¹) : ℂ))
      exact Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional.comp (by fun_prop)
    · fun_prop
  · intro g
    exact ⟨(isoQ g).withLpProdCongr 2 (isoC g), fun _ => rfl⟩
  · intro h
    have hw : witness = 1 := by simpa [h] using witnessH
    exact moved (by rw [hw, one_smul])
  · let S : Set (Q × ℂ) := ({0}ᶜ : Set Q) ×ˢ ({0}ᶜ : Set ℂ)
    let e := WithLp.homeomorphProd 2 Q ℂ
    refine ⟨e ⁻¹' S, (isOpen_compl_singleton.prod isOpen_compl_singleton).preimage e.continuous,
      ((dense_compl_singleton 0).prod (dense_compl_singleton 0)).preimage e.isOpenMap, ?_⟩
    intro v hv
    exact principal v hv.1 hv.2
  · intro L hL hp he
    have hl (k : L) : (k : G) = 1 := by
      have h₁ := exponentH (k : G) (hL k.property)
      have h₂ : orderOf k ∣ 3 := orderOf_dvd_of_pow_eq_one (Subtype.ext h₁)
      have hc := hp.orderOf_coprime (n := 3) (by decide) k
      have ho := Nat.eq_one_of_dvd_coprimes hc (dvd_refl (orderOf k)) h₂
      exact congrArg Subtype.val (orderOf_eq_one_iff.mp ho)
    have hw : w ∈ MulAction.fixedPoints L V := by
      apply MulAction.mem_fixedPoints.mpr
      intro k
      change (k : G) • w = w
      rw [hl, one_smul]
    exact moved (MulAction.mem_fixedPoints.mp (he ▸ hw) ⟨witness,witnessH⟩)
