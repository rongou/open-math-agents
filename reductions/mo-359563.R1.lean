import OMAStatements.S_mo_359563
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_359563_R1

open OMA.S_mo_359563 (IsIndecomposable Splits IsGlobalSplittingField IsRepresentationInfinite)

/-- The algebraically closed case: splitting holds for all finite-dimensional algebras,
without requiring infinite representation type. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (A : Type) [Ring A] [Algebra k A]
    [FiniteDimensional k A], IsGlobalSplittingField k A

/-- The open obstruction: over a nonclosed field, an algebra of infinite representation
 type must have a finite-dimensional indecomposable with a nonscalar residue endomorphism. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] [FiniteDimensional k A],
    ¬ IsAlgClosed k → IsRepresentationInfinite k A →
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M) (_ : Module k M)
      (_ : IsScalarTower k A M) (_ : Module.Finite k M),
      IsIndecomposable A M ∧ ∃ f : Module.End A M, ∀ c : k,
        f - c • (1 : Module.End A M) ∉ Ideal.jacobson (⊥ : Ideal (Module.End A M))

section KnownCases

private theorem finite_sqZero (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] : Module.Finite k (TrivSqZeroExt k V) := by
  let f : k × V →ₗ[k] TrivSqZeroExt k V :=
    { toFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective f fun x => ⟨(x.fst, x.snd), by cases x; rfl⟩

/-- A surjection onto the dual numbers makes their regular module indecomposable. -/
private theorem dual_indecomposable (k A : Type) [Field k] [Ring A]
    (φ : A →+* TrivSqZeroExt k k) (hφ : Function.Surjective φ) :
    letI : Module A (TrivSqZeroExt k k) := Module.compHom _ φ
    IsIndecomposable A (TrivSqZeroExt k k) := by
  let D := TrivSqZeroExt k k
  letI : Module A D := Module.compHom D φ
  change IsIndecomposable A D
  have contains_top (N : Submodule A D) (x : D) (hx : x ∈ N) (hu : IsUnit x) : N = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x', hx'⟩ := hu.exists_left_inv
    obtain ⟨a, ha⟩ := hφ (z * x')
    have h := N.smul_mem a hx
    change φ a * x ∈ N at h
    rwa [ha, mul_assoc, hx', mul_one] at h
  refine ⟨inferInstance, ?_⟩
  intro N P h
  have hm : (1 : D) ∈ N ⊔ P := h.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hm
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hxy with hu | hu
  · exact Or.inr (by simpa [contains_top N x hx hu] using h.disjoint)
  · exact Or.inl (by simpa [contains_top P y hy hu] using h.disjoint)

/-- The square-zero algebra with a two-dimensional radical has infinitely many
indecomposables over any infinite field. The parameter is detected by the annihilator. -/
private theorem sqZero_repInfinite (k : Type) [Field k] [Infinite k] :
    IsRepresentationInfinite k (TrivSqZeroExt k (k × k)) := by
  let A := TrivSqZeroExt k (k × k)
  let D := TrivSqZeroExt k k
  let ℓ (t : k) : k × k →ₗ[k] k :=
    LinearMap.fst k k k + t • LinearMap.snd k k k
  let φ (t : k) : A →ₐ[k] D := TrivSqZeroExt.map (ℓ t)
  let μ (t : k) : Module A D := Module.compHom D (φ t).toRingHom
  have tower (t : k) : @IsScalarTower k A D _ (μ t).toSMul _ := by
    letI : Module A D := μ t
    apply IsScalarTower.of_algebraMap_smul
    intro c x
    change φ t (algebraMap k A c) * x = c • x
    rw [(φ t).commutes, Algebra.smul_def]
  have hfst (t : k) (x : A) : (φ t x).fst = x.fst := TrivSqZeroExt.fst_map (ℓ t) x
  have hsnd (t : k) (x : A) : (φ t x).snd = ℓ t x.snd := TrivSqZeroExt.snd_map (ℓ t) x
  have surj (t : k) : Function.Surjective (φ t) := by
    intro x
    let y : A := ⟨x.fst, (x.snd, 0)⟩
    refine ⟨y, TrivSqZeroExt.ext (hfst t y) ?_⟩
    rw [hsnd]
    change x.snd + t * 0 = x.snd
    simp
  refine ⟨k, inferInstance, fun _ => D, fun _ => inferInstance, μ, fun _ => inferInstance,
    tower, fun _ => finite_sqZero k k, ?_, ?_⟩
  · intro t
    exact dual_indecomposable k A (φ t).toRingHom (surj t)
  · intro s t hst
    constructor
    intro e
    let a : A := TrivSqZeroExt.inr (-s, 1)
    have hs : φ s a = 0 := by
      refine TrivSqZeroExt.ext (hfst s a) ?_
      rw [hsnd]
      change -s + s * 1 = 0
      simp
    have ht : φ t a ≠ 0 := by
      intro h
      have hh := congrArg TrivSqZeroExt.snd h
      rw [hsnd] at hh
      change -s + t * 1 = 0 at hh
      exact hst (by simpa [neg_add_eq_sub, sub_eq_zero, eq_comm] using hh)
    obtain ⟨z, hz⟩ := e.surjective (1 : D)
    have he := e.map_smul a z
    change e (φ s a * z) = φ t a * e z at he
    rw [hs, zero_mul, map_zero, hz, mul_one] at he
    exact ht he.symm

/-- Fitting decomposition forces any endomorphism killing a nonzero vector to be nilpotent. -/
private theorem fitting_nilpotent (A M : Type) [Ring A] [AddCommGroup M] [Module A M]
    [IsArtinian A M] [IsNoetherian A M] (hM : IsIndecomposable A M)
    (g : Module.End A M) (x : M) (hx : x ≠ 0) (hg : g x = 0) : IsNilpotent g := by
  obtain ⟨n, hn⟩ := (Filter.eventually_atTop.1 (g.eventually_isCompl_ker_pow_range_pow))
  have hmem : x ∈ LinearMap.ker (g ^ (n + 1)) := by
    rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply, hg, map_zero]
  rcases hM.2 _ _ (hn (n + 1) (Nat.le_succ n)) with hk | hr
  · exact False.elim (hx (by simpa [hk] using hmem))
  · exact ⟨n + 1, LinearMap.range_eq_bot.mp hr⟩

/-- The substantive known case. Subtract an eigenvalue; every left multiple of the
result still kills the same eigenvector and is nilpotent by Fitting decomposition. -/
theorem algebraicallyClosed_case : H1 := by
  intro k _ _ A _ _ _ M _ _ _ _ _ hM f
  letI : Nontrivial M := hM.1
  letI : IsArtinian A M := isArtinian_of_tower k (inferInstance : IsArtinian k M)
  letI : IsNoetherian A M := isNoetherian_of_tower k (inferInstance : IsNoetherian k M)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrictScalars k)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have hfx : f x = c • x := hx.apply_eq_smul
  refine ⟨c, Ideal.mem_jacobson_iff.mpr ?_⟩
  let g : Module.End A M := f - c • 1
  have hg : g x = 0 := by
    change f x - c • x = 0
    exact sub_eq_zero.mpr hfx
  intro y
  have hnil : IsNilpotent (y * g) :=
    fitting_nilpotent A M hM (y * g) x hx.2 (by rw [Module.End.mul_apply, hg, map_zero])
  obtain ⟨z, hz⟩ := hnil.isUnit_add_one.exists_left_inv
  refine ⟨z, ?_⟩
  change z * y * g + z - 1 ∈ (⊥ : Ideal (Module.End A M))
  have hz' : z * y * g + z = 1 := by simpa [mul_add, mul_assoc] using hz
  rw [hz', sub_self]
  exact Ideal.zero_mem _

end KnownCases

/- Use the explicit square-zero algebra in the forward direction. In the converse,
   the endomorphism in the obstruction contradicts global splitting on its module. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_359563.main := by
  intro h1 h2 k _
  constructor
  · intro hk
    letI : IsAlgClosed k := hk
    let A := TrivSqZeroExt k (k × k)
    letI : FiniteDimensional k A := finite_sqZero k (k × k)
    exact ⟨A, inferInstance, inferInstance, inferInstance,
      sqZero_repInfinite k, h1 k A⟩
  · rintro ⟨A, _, _, _, hrep, hsplit⟩
    by_contra hk
    obtain ⟨M, _, _, _, _, _, hM, f, hf⟩ := h2 k A hk hrep
    obtain ⟨c, hc⟩ := hsplit M hM f
    exact hf c hc

end OMA.R_mo_359563_R1
