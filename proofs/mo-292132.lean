import OMAStatements.S_mo_292132

open scoped BigOperators TensorProduct

namespace OMA.P_mo_292132

open OMA.S_mo_292132

/-- A cyclic multiplication-star tensor makes the squared coordinate norm of `x`
equal to the pairing of `star (x * star x)` with the unit. -/
private theorem eq_zero_of_mul_star_eq_zero {A : Type} [Ring A] [HopfAlgebra ℂ A]
    [StarRing A] [StarModule ℂ A] {n : ℕ} (b : Module.Basis (Fin n) ℂ A)
    (h : IsCyclic (mulStarConstants b)) {x : A} (hx : x * star x = 0) : x = 0 := by
  let starCoord (k : Fin n) : A →ₗ[ℂ] ℂ :=
    (starLinearEquiv ℂ (A := ℂ)).toLinearMap ∘ₛₗ
      (b.coord k).comp (starLinearEquiv ℂ (A := A)).toLinearMap
  let T : A →ₗ[ℂ] A →ₗ[ℂ] A →ₗ[ℂ] ℂ :=
    ∑ k, (LinearMap.mul ℂ A).compr₂ ((starCoord k).smulRight (b.coord k))
  have eval (a d e : A) : T a d e = ∑ k, star (b.repr (star (a * d)) k) * b.repr e k := by
    simp [T, starCoord, Module.Basis.coord_apply, smul_eq_mul]
  have extend {f g : A →ₗ[ℂ] ℂ} (hfg : ∀ i, f (b i) = g (b i)) (a : A) : f a = g a :=
    DFunLike.congr_fun (b.ext hfg) a
  have cyclic (a d e : A) : T a d e = T d e a := by
    refine extend (f := (T.flip d).flip e) (g := T d e) ?_ a
    intro i
    refine extend (f := (T (b i)).flip e) (g := (T.flip e).flip (b i)) ?_ d
    intro j
    refine extend (f := T (b i) (b j)) (g := (T (b j)).flip (b i)) ?_ e
    intro k
    change T (b i) (b j) (b k) = T (b j) (b k) (b i)
    simpa [eval, Finsupp.single_apply, mul_ite, mulStarConstants] using
      congrArg (star : ℂ → ℂ) (h i j k)
  have hnorm : (∑ k, star (b.repr x k) * b.repr x k) = 0 := by
    simpa [eval, hx] using (cyclic x (star x) 1).symm
  have hnormReal : (∑ k, Complex.normSq (b.repr x k)) = 0 := by
    calc
      _ = Complex.reLm (∑ k, star (b.repr x k) * b.repr x k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change _ = (star (b.repr x k) * b.repr x k).re
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      _ = 0 := by rw [hnorm, map_zero]
  apply b.ext_elem_iff.mpr
  intro k
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    Complex.normSq_nonneg (b.repr x k)).mp hnormReal k (Finset.mem_univ _)
  simpa using Complex.normSq_eq_zero.mp hzero

private abbrev H := AddMonoidAlgebra ℂ (ZMod 4)

open AddMonoidAlgebra

/-- Coefficientwise conjugation fixes every group element of the cyclic group of order four. -/
noncomputable scoped instance coefficientStar : StarRing H where
  star := mapRingHom (ZMod 4) (starRingEnd ℂ)
  star_involutive a := by
    apply AddMonoidAlgebra.ext
    ext g
    simp only [coeff_mapRingHom, ← Complex.star_def, star_star]
  star_mul a b := by
    change mapRingHom (ZMod 4) (starRingEnd ℂ) (a * b) = _
    rw [map_mul, mul_comm]
  star_add a b := map_add (mapRingHom (ZMod 4) (starRingEnd ℂ)) a b

@[simp] private theorem coeff_star (a : H) (g : ZMod 4) :
    (star a).coeff g = star (a.coeff g) :=
  coeff_mapRingHom _ _ _

@[simp] private theorem star_single (g : ZMod 4) (r : ℂ) :
    star (single g r : H) = single g (star r) :=
  mapRingHom_single _ _ _

scoped instance coefficientStarModule : StarModule ℂ H where
  star_smul r a := by
    apply AddMonoidAlgebra.ext
    ext g
    simp [coeff_smul, star_mul, mul_comm]

private theorem isKac : IsKacAlgebra H := by
  refine ⟨inferInstance, ?_⟩
  let Δ : H →ₗ[ℂ] H ⊗[ℂ] H := CoalgebraStruct.comul
  change ∀ a : H, Δ (star a) = star (Δ a)
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a d ha hd => simp only [star_add, map_add, ha, hd]
  | single g r =>
    let u : H := single g 1
    have hu : Δ u = u ⊗ₜ[ℂ] u :=
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) g).comul_eq_tmul_self
    have hs (r : ℂ) : (single g r : H) = r • u := by simp [u]
    have hsu : star u = u := by simp [u]
    simp only [hs, star_smul, hsu, map_smul, hu, TensorProduct.star_tmul]

/-- The nonzero element `(1 + i u)(1 - u²)` has zero product with its star. -/
private theorem exists_mul_star_eq_zero : ∃ x : H, x ≠ 0 ∧ x * star x = 0 := by
  let u : H := single 1 1
  let x : H := (1 + Complex.I • u) * (1 - u ^ 2)
  have h2 : u ^ 2 = single 2 1 := by
    rw [pow_two, show u = single 1 1 from rfl, single_mul_single, mul_one]
    congr 1
  have h4 : u ^ 4 = 1 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, h2, pow_two, single_mul_single, mul_one,
      AddMonoidAlgebra.one_def]
    congr 1
  have hx : x ≠ 0 := by
    intro h
    have hc := congrArg (fun a : H => a.coeff (0 : ZMod 4)) h
    change ((1 + Complex.I • u) * (1 - u ^ 2)).coeff 0 = (0 : H).coeff 0 at hc
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h30 : (1 + 2 : ZMod 4) ≠ 0 := by decide
    simp [h2, u, AddMonoidAlgebra.one_def, add_mul, mul_sub, single_mul_single,
      h10, h20, h30] at hc
  have hu : star u = u := by simp [u]
  have hs : star x = (1 - Complex.I • u) * (1 - u ^ 2) := by
    simp [x, hu, sub_eq_add_neg, mul_comm]
  refine ⟨x, hx, ?_⟩
  let v : H := algebraMap ℂ H Complex.I
  have hv : v ^ 2 = -1 := by
    rw [show v = algebraMap ℂ H Complex.I from rfl, ← map_pow, pow_two, Complex.I_mul_I]
    simp [AddMonoidAlgebra.one_def]
  rw [hs]
  change ((1 + Complex.I • u) * (1 - u ^ 2)) * ((1 - Complex.I • u) * (1 - u ^ 2)) = 0
  simp only [Algebra.smul_def]
  change ((1 + v * u) * (1 - u ^ 2)) * ((1 - v * u) * (1 - u ^ 2)) = 0
  calc
    _ = (1 - v ^ 2 * u ^ 2) * (1 - u ^ 2) ^ 2 := by ring
    _ = (1 - u ^ 4) * (1 - u ^ 2) := by rw [hv]; ring
    _ = 0 := by rw [h4, sub_self, zero_mul]

end OMA.P_mo_292132

open OMA.P_mo_292132
open scoped OMA.P_mo_292132

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292132.main) := by
  intro h
  obtain ⟨n, b, hb, _⟩ := h H isKac
  obtain ⟨x, hne, hzero⟩ := exists_mul_star_eq_zero
  exact hne (eq_zero_of_mul_star_eq_zero b hb hzero)
