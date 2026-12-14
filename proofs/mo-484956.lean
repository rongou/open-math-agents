import OMAStatements.S_mo_484956
/- References:
color, Invariant bilinear form of irreducible representation of Hopf algebra (2024),
https://mathoverflow.net/questions/484956 (problem source).
-/

namespace MO484956

open TensorProduct Coalgebra OMA.S_mo_484956

abbrev K := LaurentSeries ℂ
abbrev V := K × K

noncomputable def area (v w : V) : K := v.1 * w.2 - v.2 * w.1

theorem scalar (r : ℂ) (x : K) : r • x = (HahnSeries.single 0 r : K) * x :=
  HahnSeries.single_zero_mul_eq_smul.symm

-- The group of complex-linear automorphisms preserving the K-valued determinant.
def group : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | ∀ v w, area (g v) (g w) = area v w}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh := fun v w =>
    (hg (h v) (h w)).trans (hh v w)
  inv_mem' {g} hg := by
    intro v w
    simpa using (hg (g.symm v) (g.symm w)).symm

abbrev H := MonoidAlgebra ℂ group

noncomputable def matrix (a b c d : K) : V →ₗ[ℂ] V where
  toFun v := (a * v.1 + c * v.2, b * v.1 + d * v.2)
  map_add' := by
    intro v w
    apply Prod.ext <;> dsimp <;> ring
  map_smul' := by
    intro r v
    apply Prod.ext
    · change a * (r • v.1) + c * (r • v.2) = r • (a * v.1 + c * v.2)
      simp only [scalar]
      ring
    · change b * (r • v.1) + d * (r • v.2) = r • (b * v.1 + d * v.2)
      simp only [scalar]
      ring

theorem matrix_inverse (a b c d : K) (h : a * d - b * c = 1) (v : V) :
    matrix a b c d (matrix d (-b) (-c) a v) = v := by
  apply Prod.ext
  · change a * (d * v.1 + -c * v.2) + c * (-b * v.1 + a * v.2) = v.1
    calc
      _ = (a * d - b * c) * v.1 := by ring
      _ = _ := by rw [h, one_mul]
  · change b * (d * v.1 + -c * v.2) + d * (-b * v.1 + a * v.2) = v.2
    calc
      _ = (a * d - b * c) * v.2 := by ring
      _ = _ := by rw [h, one_mul]

noncomputable def matrixEquiv (a b c d : K) (h : a * d - b * c = 1) : V ≃ₗ[ℂ] V :=
  { matrix a b c d with
    invFun := matrix d (-b) (-c) a
    left_inv := by
      intro v
      have h' : d * a - (-b) * (-c) = 1 := by
        calc
          _ = a * d - b * c := by ring
          _ = 1 := h
      change matrix d (-b) (-c) a (matrix a b c d v) = v
      simpa only [neg_neg] using matrix_inverse d (-b) (-c) a h' v
    right_inv := matrix_inverse a b c d h }

noncomputable def groupMatrix (a b c d : K) (h : a * d - b * c = 1) : group :=
  ⟨matrixEquiv a b c d h, by
    intro v w
    change area (matrix a b c d v) (matrix a b c d w) = area v w
    calc
      _ = (a * d - b * c) * area v w := by unfold area matrix; dsimp; ring
      _ = _ := by rw [h, one_mul]⟩

-- Complete each nonzero first column to a determinant-one matrix.
theorem orbit (v : V) (hv : v ≠ 0) : ∃ g : group, g.val (1, 0) = v := by
  classical
  obtain ⟨a, b⟩ := v
  have build (c d : K) (h : a * d - b * c = 1) :
      ∃ g : group, g.val (1, 0) = (a, b) := by
    refine ⟨groupMatrix a b c d h, ?_⟩
    change (a * 1 + c * 0, b * 1 + d * 0) = (a, b)
    simp
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      exact hv (Prod.ext ha hb)
    apply build (-b⁻¹) 0
    calc
      _ = b * b⁻¹ := by rw [ha]; ring
      _ = 1 := mul_inv_cancel₀ hb
  · exact build 0 a⁻¹ (by simp [ha])

noncomputable def groupRep : group →* Module.End ℂ V where
  toFun g := g.val.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def rep : H →ₐ[ℂ] Module.End ℂ V :=
  MonoidAlgebra.lift ℂ _ group groupRep

theorem rep_of (g : group) (v : V) :
    rep (MonoidAlgebra.of ℂ group g) v = g.val v := by
  rw [rep, MonoidAlgebra.lift_of]
  rfl

theorem irreducible : IsIrreducibleRep rep := by
  refine ⟨inferInstance, fun W hW => ?_⟩
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hv, hv₀⟩ : ∃ v ∈ W, v ≠ 0 := by
    by_contra! hn
    exact h (W.eq_bot_iff.mpr hn)
  have stable (g : group) (x : V) (hx : x ∈ W) : g.val x ∈ W := by
    simpa only [rep_of] using hW (MonoidAlgebra.of ℂ group g) x hx
  obtain ⟨g, hg⟩ := orbit v hv₀
  have he : ((1, 0) : V) ∈ W := by
    rw [← hg] at hv
    simpa using stable g⁻¹ (g.val (1, 0)) hv
  apply Submodule.eq_top_iff'.mpr
  intro w
  by_cases hw : w = 0
  · exact hw ▸ W.zero_mem
  obtain ⟨k, hk⟩ := orbit w hw
  exact hk ▸ stable k (1, 0) he

noncomputable def areaLinear : V →ₗ[ℂ] V →ₗ[ℂ] K :=
  LinearMap.mk₂ ℂ area
    (by intro u v w; simp only [area, Prod.fst_add, Prod.snd_add]; ring)
    (by
      intro r v w
      simp only [area, Prod.smul_fst, Prod.smul_snd, scalar]
      ring)
    (by intro u v w; simp only [area, Prod.fst_add, Prod.snd_add]; ring)
    (by
      intro r v w
      simp only [area, Prod.smul_fst, Prod.smul_snd, scalar]
      ring)

noncomputable def form (n : ℤ) : V ⊗[ℂ] V →ₗ[ℂ] ℂ :=
  (HahnSeries.coeff.linearMap n).comp (TensorProduct.lift areaLinear)

theorem form_tmul (n : ℤ) (v w : V) :
    form n (v ⊗ₜ[ℂ] w) = (area v w).coeff n := by
  simp [form, areaLinear]

theorem form_invariant (n : ℤ) : IsHopfInvariant rep (form n) := by
  intro ξ v w
  -- Group elements have diagonal comultiplication and counit one.
  induction ξ using MonoidAlgebra.induction_on with
  | of g =>
    let x : H := MonoidAlgebra.of ℂ group g
    have hx : IsGroupLikeElem ℂ x :=
      MonoidAlgebra.isGroupLikeElem_single_one (A := ℂ) g
    change form n (actTensor rep (comul x) (v ⊗ₜ[ℂ] w)) =
      counit x * form n (v ⊗ₜ[ℂ] w)
    rw [hx.comul_eq_tmul_self, hx.counit_eq_one, one_mul]
    have h : area (g.val v) (g.val w) = area v w := g.property v w
    have ht : actTensor rep (x ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] w) =
        rep x v ⊗ₜ[ℂ] rep x w := by simp [actTensor]
    rw [ht]
    change form n (rep (MonoidAlgebra.of ℂ group g) v ⊗ₜ[ℂ]
      rep (MonoidAlgebra.of ℂ group g) w) = form n (v ⊗ₜ[ℂ] w)
    rw [rep_of, rep_of, form_tmul, form_tmul, h]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy, add_mul]
  | smul r x hx =>
    simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul, mul_assoc]

theorem form_test (n m : ℤ) :
    form n (((1, 0) : V) ⊗ₜ[ℂ] ((0, HahnSeries.single m (1 : ℂ)) : V)) =
      if n = m then 1 else 0 := by
  classical
  rw [form_tmul]
  simp [area, HahnSeries.coeff_single]

theorem form_ne_zero : form 0 ≠ 0 := by
  intro h
  have he := form_test 0 0
  simp [h] at he

theorem no_scalar (c : ℂ) : form 1 ≠ c • form 0 := by
  intro h
  have hval := LinearMap.congr_fun h
    (((1, 0) : V) ⊗ₜ[ℂ] ((0, HahnSeries.single (1 : ℤ) (1 : ℂ)) : V))
  norm_num [LinearMap.smul_apply, form_test] at hval

end MO484956

theorem OMA.solution : type_of% @OMA.S_mo_484956.main := by
  intro h
  obtain ⟨c, hc⟩ := h MO484956.H MO484956.V MO484956.rep MO484956.irreducible
    (MO484956.form 0) (MO484956.form 1) (MO484956.form_invariant 0)
    (MO484956.form_invariant 1) MO484956.form_ne_zero
  exact MO484956.no_scalar c hc
