import OMAStatements.S_mo_48165

open scoped RealInnerProductSpace
open Polynomial

namespace OMA.X_mo_48165

def translation : Equiv.Perm (ZMod 7) :=
  Equiv.addRight 1

def dilation : Equiv.Perm (ZMod 7) where
  toFun x := 2 * x
  invFun x := 4 * x
  left_inv x := by
    change (4 : ZMod 7) * (2 * x) = x
    rw [← mul_assoc, show (4 * 2 : ZMod 7) = 1 by decide, one_mul]
  right_inv x := by
    change (2 : ZMod 7) * (4 * x) = x
    rw [← mul_assoc, show (2 * 4 : ZMod 7) = 1 by decide, one_mul]

abbrev affineGroup := Subgroup.closure ({translation, dilation} : Set (Equiv.Perm (ZMod 7)))

def a : affineGroup := ⟨translation, Subgroup.subset_closure (by simp)⟩

def b : affineGroup := ⟨dilation, Subgroup.subset_closure (by simp)⟩

theorem a_ne_one : a ≠ 1 := by
  intro h
  have he := congrArg (fun x : affineGroup => x.1 (0 : ZMod 7)) h
  exact (show (1 : ZMod 7) ≠ 0 by decide) (by simpa [a, translation] using he)

theorem a_pow : a ^ 7 = 1 := by
  apply Subtype.ext
  change translation ^ 7 = 1
  ext x
  fin_cases x <;> decide

theorem conjugation : b * a = a ^ 2 * b := by
  apply Subtype.ext
  change dilation * translation = translation ^ 2 * dilation
  ext x
  fin_cases x <;> decide

theorem generated : Subgroup.closure ({a, b} : Set affineGroup) = ⊤ := by
  rw [← Subgroup.map_subtype_inj, MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  congr 1
  simp [Set.image_insert_eq, Set.image_singleton, a, b]

section Centering

variable {G E : Type*} [Fintype G] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def centered (p : G → E) (g : G) : E :=
  p g - (Fintype.card G : ℝ)⁻¹ • ∑ j, p j

omit [Group G] in
theorem centered_injective {p : G → E} (hp : Function.Injective p) :
    Function.Injective (centered p) := by
  intro x y h
  apply hp
  exact sub_left_inj.mp h

theorem centered_equivariant (p : G → E) (s : E ≃ᵃⁱ[ℝ] E) (k : G)
    (hs : ∀ g, s (p g) = p (k * g)) (g : G) :
    centered p (k * g) = s.linearIsometryEquiv (centered p g) := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  let L := s.linearIsometryEquiv.toLinearMap
  have hf (j : G) : p (k * j) = L (p j) + s 0 := by
    rw [← hs]
    simpa [L] using s.map_vadd (0 : E) (p j)
  have hsum : (∑ j, p j) = (∑ j, L (p j)) + (Fintype.card G : ℝ) • s 0 := by
    calc
      (∑ j, p j) = ∑ j, p (k * j) := (Equiv.sum_comp (Equiv.mulLeft k) p).symm
      _ = _ := by
        simp only [hf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Nat.cast_smul_eq_nsmul]
  change centered p (k * g) = L (centered p g)
  calc
    centered p (k * g) = (L (p g) + s 0) -
          (Fintype.card G : ℝ)⁻¹ • ((∑ j, L (p j)) + (Fintype.card G : ℝ) • s 0) := by
      rw [centered, hf, hsum]
    _ = L (centered p g) := by
      rw [centered, map_sub, map_smul, map_sum, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
      abel

end Centering

section Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem quadratic (hE : Module.finrank ℝ E = 2) (L : Module.End ℝ E) :
    ∃ c : ℝ, ∀ x, L (L x) = c • L x - L.det • x := by
  let basis : Module.Basis (Fin 2) ℝ E :=
    (Module.finBasis ℝ E).reindex (finCongr hE)
  let M := LinearMap.toMatrix basis basis L
  refine ⟨M.trace, fun x => ?_⟩
  have h := L.aeval_self_charpoly
  rw [← LinearMap.charpoly_toMatrix L basis, Matrix.charpoly_fin_two] at h
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, LinearMap.det_toMatrix] at h
  have hx := LinearMap.congr_fun h x
  simp only [pow_two, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply] at hx
  dsimp [M]
  linear_combination (norm := module) hx

omit [FiniteDimensional ℝ E] in
theorem pow_apply_smul_of_eigen (L : Module.End ℝ E) (x : E) (r : ℝ)
    (h : L x = r • x) (n : ℕ) : (L ^ n) x = r ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, ← pow_succ]

omit [FiniteDimensional ℝ E] in
theorem odd_orbit_basis (hE : Module.finrank ℝ E = 2) (L : Module.End ℝ E)
    {n : ℕ} (hn : Odd n) (x : E) (hpow : (L ^ n) x = x) (hmove : L x ≠ x) :
    ∃ basis : Module.Basis (Fin 2) ℝ E, basis 0 = L x ∧ basis 1 = x := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hmove (L.map_zero)
  let pair : Fin 2 → E := ![L x, x]
  have hi : LinearIndependent ℝ pair := by
    apply linearIndependent_fin2.mpr
    refine ⟨hx, fun r hr => ?_⟩
    change r • x = L x at hr
    have hh := pow_apply_smul_of_eigen L x r hr.symm n
    rw [hpow] at hh
    have heq : r ^ n = 1 :=
      smul_left_injective ℝ hx (hh.symm.trans (one_smul ℝ x).symm)
    have : r ^ n = (1 : ℝ) ^ n := by simpa using heq
    have he : r = 1 := hn.pow_injective this
    exact hmove (by simpa [he] using hr.symm)
  let basis := basisOfLinearIndependentOfCardEqFinrank hi (by simp [hE])
  have hb := coe_basisOfLinearIndependentOfCardEqFinrank hi (by simp [hE])
  exact ⟨basis, congrFun hb 0, congrFun hb 1⟩

omit [FiniteDimensional ℝ E] in
theorem power_apply_of_shift {G : Type*} [Group G] (L : Module.End ℝ E)
    (p : G → E) (a : G) (h : ∀ g, p (a * g) = L (p g)) (n : ℕ) (g : G) :
    (L ^ n) (p g) = p (a ^ n * g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, mul_assoc, ih, h]

/-- An injective shadow permuted in cycles of length seven spans the plane after centering. -/
theorem first_plane_rotation {G : Type*} [Group G] (hE : Module.finrank ℝ E = 2)
    (s : E ≃ₗᵢ[ℝ] E) (p : G → E) (hp : Function.Injective p) (a : G)
    (ha : a ≠ 1) (ha7 : a ^ 7 = 1) (hs : ∀ g, p (a * g) = s (p g)) :
    ∃ (basis : Module.Basis (Fin 2) ℝ E) (c : ℝ),
      basis 0 = p a ∧ basis 1 = p 1 ∧ c ≠ 2 ∧
      ∀ g, p (a * g) + p (a⁻¹ * g) = c • p g := by
  let L : Module.End ℝ E := s.toLinearMap
  have hpow (g : G) : (L ^ 7) (p g) = p g := by
    rw [power_apply_of_shift L p a hs, ha7, one_mul]
  have hmove : L (p 1) ≠ p 1 := by
    intro hh
    have hh' : s (p 1) = p 1 := hh
    exact ha (hp (by simpa only [mul_one, hh'] using hs 1))
  obtain ⟨basis, hb0, hb1⟩ := odd_orbit_basis hE L (n := 7) (by decide) (p 1) (hpow 1) hmove
  have hb0' : basis 0 = p a := by
    rw [hb0]
    change s (p 1) = p a
    simpa only [mul_one] using (hs 1).symm
  have hL7 : L ^ 7 = 1 := by
    apply basis.ext
    intro i
    fin_cases i
    · change (L ^ 7) (basis 0) = basis 0
      simpa only [hb0'] using hpow a
    · change (L ^ 7) (basis 1) = basis 1
      simpa only [hb1] using hpow 1
  have hd7 : L.det ^ 7 = (1 : ℝ) ^ 7 := by
    simpa using congrArg (fun g : Module.End ℝ E => LinearMap.det g) hL7
  have hd : L.det = 1 := (show Odd 7 by decide).pow_injective hd7
  obtain ⟨c, hc⟩ := quadratic hE L
  have hrec (x : E) : L (L x) = c • L x - x := by simpa [hd] using hc x
  have hc2 : c ≠ 2 := by
    intro he
    let x := p 1
    have hy : L (L x - x) = L x - x := by
      rw [map_sub, hrec, he]
      module
    have hiter (n : ℕ) : (L ^ n) x = x + (n : ℝ) • (L x - x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, hy, Nat.cast_succ]
        module
    have hz := hiter 7
    rw [hL7] at hz
    have hz' : (7 : ℝ) • (L x - x) = 0 := by
      apply add_left_cancel (a := x)
      simpa only [add_zero, Module.End.one_apply, Nat.cast_ofNat] using hz.symm
    exact hmove (sub_eq_zero.mp ((smul_eq_zero.mp hz').resolve_left (by norm_num)))
  refine ⟨basis, c, hb0', hb1, hc2, fun g => ?_⟩
  have h1 : L (p (a⁻¹ * g)) = p g := by
    change s (p (a⁻¹ * g)) = p g
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using (hs (a⁻¹ * g)).symm
  have hf (j : G) : L (p j) = p (a * j) := (hs j).symm
  have h2 := hrec (p (a⁻¹ * g))
  rw [h1, hf] at h2
  calc
    p (a * g) + p (a⁻¹ * g) =
        (c • p g - p (a⁻¹ * g)) + p (a⁻¹ * g) := by rw [h2]
    _ = c • p g := sub_add_cancel _ _

end Plane

section Shifts

variable {G : Type*} [Group G]

def symmetricShift (a : G) (k : ℤ) (u : G → ℝ) (g : G) : ℝ :=
  u (a ^ k * g) + u (a ^ (-k) * g)

def doubleShift (a : G) : Module.End ℝ (G → ℝ) where
  toFun u := symmetricShift a 1 u
  map_add' u v := by
    funext g
    simp only [symmetricShift, Pi.add_apply]
    abel
  map_smul' r u := by
    funext g
    simp [symmetricShift, mul_add]

theorem shift_recurrence (a : G) (u : G → ℝ) (c : ℝ)
    (h : ∀ g, symmetricShift a 1 u g = c * u g) (k : ℤ) (g : G) :
    symmetricShift a (k + 1) u g =
      c * symmetricShift a k u g - symmetricShift a (k - 1) u g := by
  have hpos := h (a ^ k * g)
  have hneg := h (a ^ (-k) * g)
  simp only [symmetricShift, ← mul_assoc, ← zpow_add] at hpos hneg ⊢
  rw [show 1 + k = k + 1 by omega, show -1 + k = k - 1 by omega] at hpos
  rw [show 1 + -k = -(k - 1) by omega, show -1 + -k = -(k + 1) by omega] at hneg
  linear_combination hpos + hneg

theorem shift_coefficients (a : G) (u : G → ℝ) (c : ℝ)
    (h : ∀ g, symmetricShift a 1 u g = c * u g) :
    (∀ g, symmetricShift a 2 u g = (c ^ 2 - 2) * u g) ∧
    (∀ g, symmetricShift a 3 u g = (c ^ 3 - 3 * c) * u g) ∧
    (∀ g, symmetricShift a 4 u g = (c ^ 4 - 4 * c ^ 2 + 2) * u g) := by
  have h2 (g) : symmetricShift a 2 u g = (c ^ 2 - 2) * u g := by
    have hh := shift_recurrence a u c h 1 g
    norm_num at hh
    rw [hh, h]
    simp only [symmetricShift, neg_zero, zpow_zero, one_mul]
    ring
  have h3 (g) : symmetricShift a 3 u g = (c ^ 3 - 3 * c) * u g := by
    have hh := shift_recurrence a u c h 2 g
    norm_num at hh
    rw [hh, h2, h]
    ring
  refine ⟨h2, h3, fun g => ?_⟩
  have hh := shift_recurrence a u c h 3 g
  norm_num at hh
  rw [hh, h3, h2]
  ring

theorem equal_order_seven_shifts (a : G) (ha : a ^ 7 = 1) (u : G → ℝ) (g : G) :
    symmetricShift a 4 u g = symmetricShift a 3 u g := by
  have ha' : a ^ (7 : ℤ) = 1 := by exact_mod_cast ha
  have hper (n : ℤ) : a ^ (n + 7) = a ^ n := by rw [zpow_add, ha', mul_one]
  have h4 : a ^ (4 : ℤ) = a ^ (-3 : ℤ) := by simpa using hper (-3)
  have h3 : a ^ (3 : ℤ) = a ^ (-4 : ℤ) := by simpa using hper (-4)
  rw [symmetricShift, symmetricShift, h4, ← h3, add_comm]

/-- The symmetric shifts of orders one, two and three have distinct first eigenvalues. -/
theorem coefficient_separation (a : G) (ha : a ^ 7 = 1) (u : G → ℝ) (hu : u ≠ 0)
    (c : ℝ) (hc : c ≠ 2) (h : ∀ g, symmetricShift a 1 u g = c * u g) :
    c ≠ c ^ 2 - 2 ∧ c ≠ c ^ 3 - 3 * c := by
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hu
  have hg' : u g ≠ 0 := hg
  obtain ⟨_, h3, h4⟩ := shift_coefficients a u c h
  have hsame := equal_order_seven_shifts a ha u g
  rw [h3, h4] at hsame
  have he := mul_right_cancel₀ hg' hsame
  have hfactor : (c - 2) * (c ^ 3 + c ^ 2 - 2 * c - 1) = 0 := by
    linear_combination he
  have hpoly := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hc)
  constructor
  · intro ht
    have hz : (c - 2) * (c + 1) = 0 := by linear_combination -ht
    have heq : c = -1 := by linarith [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)]
    norm_num [heq] at hpoly
  · intro ht
    have hz : (c - 2) * (c * (c + 2)) = 0 := by linear_combination -ht
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)) with hzero | hm
    · norm_num [hzero] at hpoly
    · have heq : c = -2 := by linarith
      norm_num [heq] at hpoly

theorem shifted_eigenvector (a d : G) (k : ℤ) (u : G → ℝ) (c : ℝ)
    (hconj : d * a = a ^ k * d) (h : ∀ g, symmetricShift a k u g = c * u g) :
    doubleShift a (fun g => u (d * g)) = c • (fun g => u (d * g)) := by
  have hneg : d * a⁻¹ = a ^ (-k) * d := by
    rw [zpow_neg]
    calc
      d * a⁻¹ = (a ^ k)⁻¹ * ((a ^ k * d) * a⁻¹) := by group
      _ = (a ^ k)⁻¹ * d := by rw [← hconj]; group
  funext g
  change u (d * (a ^ (1 : ℤ) * g)) + u (d * (a ^ (-1 : ℤ) * g)) = c * u (d * g)
  simp only [zpow_one, zpow_neg, ← mul_assoc]
  rw [hconj, hneg, mul_assoc, mul_assoc]
  simpa only [symmetricShift] using h (d * g)

theorem eigenvectors_force_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Module.End ℝ V) (x y z : V) (c c₂ c₃ d e : ℝ)
    (hx : D x = c • x) (hy : D y = c₂ • y) (hz : D z = c₃ • z)
    (h₂ : c ≠ c₂) (h₃ : c ≠ c₃) (hd : d ≠ 0) (h : z = e • y - d • x) :
    x = 0 := by
  let P : Module.End ℝ V := (D - c₂ • 1) * (D - c₃ • 1)
  have hP (v : V) (r : ℝ) (hv : D v = r • v) :
      P v = ((r - c₃) * (r - c₂)) • v := by
    have h' (s : ℝ) : (D - s • 1) v = (r - s) • v := by
      simp [hv, sub_smul]
    rw [show P v = (D - c₂ • 1) ((D - c₃ • 1) v) by rfl, h', map_smul, h', smul_smul]
  have hh := (congrArg P h).symm
  simp only [map_sub, map_smul, hP z c₃ hz, hP y c₂ hy, hP x c hx, sub_self, zero_mul,
    mul_zero, zero_smul, smul_zero, zero_sub, neg_eq_zero] at hh
  exact (smul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hd)).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr h₃) (sub_ne_zero.mpr h₂))

end Shifts

theorem conjugation_sq : b ^ 2 * a = a ^ 4 * b ^ 2 := by
  calc
    b ^ 2 * a = b * (b * a) := by simp only [pow_two, mul_assoc]
    _ = b * (a ^ 2 * b) := by rw [conjugation]
    _ = (b * a) * a * b := by simp only [pow_two, mul_assoc]
    _ = (a ^ 2 * b) * a * b := by rw [conjugation]
    _ = a ^ 2 * (b * a) * b := by group
    _ = a ^ 4 * b ^ 2 := by
      rw [conjugation]
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem centered_map {G E F : Type*} [Fintype G] [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (p : G → E) (g : G) :
    centered (fun j => L (p j)) g = L (centered p g) := by
  simp [centered]

end OMA.X_mo_48165

open OMA.X_mo_48165 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48165.main) := by
  classical
  let : Fintype affineGroup := Fintype.ofFinite _
  intro h
  obtain ⟨f, V, W, hV, hW, hinjV, _, s, t, hs, ht⟩ :=
    h affineGroup a b generated
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hle := Submodule.finrank_le (V ⊔ W)
  rw [finrank_euclideanSpace_fin] at hle
  -- Measuring along a common direction reads the same coordinate from both shadows.
  obtain ⟨v, hv, hv0⟩ := (V ⊓ W).ne_bot_iff.mp (by
    intro hz
    rw [hz, finrank_bot, hV, hW] at hsum
    omega)
  let vV : V := ⟨v, hv.1⟩
  let vW : W := ⟨v, hv.2⟩
  let ℓV : V →ₗ[ℝ] ℝ := innerₛₗ ℝ vV
  let ℓW : W →ₗ[ℝ] ℝ := innerₛₗ ℝ vW
  let p := centered (fun g => V.orthogonalProjectionOnto (f g))
  let q := centered (fun g => W.orthogonalProjectionOnto (f g))
  let u : affineGroup → ℝ := fun g => ℓV (p g)
  have hp (g : affineGroup) : p (a * g) = s.linearIsometryEquiv (p g) :=
    centered_equivariant _ s a hs g
  have hq (g : affineGroup) : q (b * g) = t.linearIsometryEquiv (q g) :=
    centered_equivariant _ t b ht g
  have huW (g : affineGroup) : u g = ℓW (q g) := by
    change ℓV (centered (fun j => V.orthogonalProjectionOnto (f j)) g) =
      ℓW (centered (fun j => W.orthogonalProjectionOnto (f j)) g)
    rw [centered_map, centered_map]
    change ⟪vV, V.orthogonalProjectionOnto (centered f g)⟫ =
      ⟪vW, W.orthogonalProjectionOnto (centered f g)⟫
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  obtain ⟨basis, c, hb0, hb1, hc, hrot⟩ :=
    first_plane_rotation hV s.linearIsometryEquiv p (centered_injective hinjV) a
      a_ne_one a_pow hp
  have hu : u ≠ 0 := by
    intro hz
    have hl : ℓV = 0 := by
      apply basis.ext
      intro i
      fin_cases i
      · change ℓV (basis 0) = 0
        simpa only [hb0, u, Pi.zero_apply] using congrFun hz a
      · change ℓV (basis 1) = 0
        simpa only [hb1, u, Pi.zero_apply] using congrFun hz 1
    have hzero := LinearMap.congr_fun hl vV
    change ⟪vV, vV⟫ = 0 at hzero
    exact hv0 (congrArg Subtype.val (inner_self_eq_zero.mp hzero))
  have h1 (g : affineGroup) : symmetricShift a 1 u g = c * u g := by
    simpa only [u, symmetricShift, zpow_one, zpow_neg, map_add, map_smul, smul_eq_mul] using
      congrArg ℓV (hrot g)
  have hx : doubleShift a u = c • u := funext h1
  obtain ⟨h₂, h₃, h₄⟩ := shift_coefficients a u c h1
  have hy := shifted_eigenvector a b 2 u (c ^ 2 - 2) (by exact_mod_cast conjugation) h₂
  have hz := shifted_eigenvector a (b ^ 2) 4 u (c ^ 3 - 3 * c)
    (by exact_mod_cast conjugation_sq)
    (fun g => (equal_order_seven_shifts a a_pow u g).trans (h₃ g))
  obtain ⟨hc₂, hc₃⟩ := coefficient_separation a a_pow u hu c hc h1
  -- The second plane gives a quadratic relation among these three translates.
  let L : Module.End ℝ W := t.linearIsometryEquiv.toLinearMap
  have hd : L.det ≠ 0 := by
    change LinearMap.det t.linearIsometryEquiv.toLinearEquiv.toLinearMap ≠ 0
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero t.linearIsometryEquiv.toLinearEquiv.det
  obtain ⟨e, he⟩ := quadratic hW L
  have hrel : (fun g => u (b ^ 2 * g)) =
      e • (fun g => u (b * g)) - L.det • u := by
    funext g
    have hrec := he (q g)
    change L (L (q g)) = e • L (q g) - L.det • q g at hrec
    have hb (j : affineGroup) : L (q j) = q (b * j) := (hq j).symm
    rw [hb, hb, ← mul_assoc, ← pow_two] at hrec
    simpa only [huW, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul] using congrArg ℓW hrec
  exact hu (eigenvectors_force_zero (doubleShift a) u _ _ _ _ _ _ _ hx hy hz hc₂ hc₃ hd hrel)
