import OMAStatements.S_mo_440201

open OMA.S_mo_440201

namespace OMA.P_mo_440201

theorem part_a {𝕜 X : Type*} [RCLike 𝕜] (H : Submodule 𝕜 (X → 𝕜)) (h1 : (1 : X → 𝕜) ∈ H)
    (S : Set (X → 𝕜)) : Algebra.adjoin 𝕜 S ∈ AlgebrasIn H ↔ ProductsIn H S := by
  constructor
  · intro hA l hl
    exact hA _ (Subalgebra.list_prod_mem _ (fun f hf => Algebra.subset_adjoin (hl f hf)))
  · intro hP f hf
    have hf' : f ∈ Subalgebra.toSubmodule (Algebra.adjoin 𝕜 S) := hf
    rw [Algebra.adjoin_eq_span] at hf'
    refine (Submodule.span_le.mpr ?_) hf'
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    exact hP l hl

def multAlg {𝕜 X : Type*} [RCLike 𝕜] (H : Submodule 𝕜 (X → 𝕜)) : Subalgebra 𝕜 (X → 𝕜) where
  carrier := {f | Multiplies H f}
  mul_mem' := by
    intro a b ha hb g hg
    rw [mul_assoc]
    exact ha _ (hb g hg)
  one_mem' := by
    intro g hg
    simpa using hg
  add_mem' := by
    intro a b ha hb g hg
    rw [add_mul]
    exact H.add_mem (ha g hg) (hb g hg)
  zero_mem' := by
    intro g hg
    simp
  algebraMap_mem' := by
    intro r g hg
    rw [← Algebra.smul_def]
    exact H.smul_mem r hg

def fA : Bool × Bool → ℝ := fun p => if p.1 = false then 1 else 0
def gA : Bool × Bool → ℝ := fun p => if p.2 = false then 1 else 0

def JA : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ((Bool × Bool) → ℝ) where
  toFun u := fun p => u 0 + u 1 * fA p + u 2 * gA p
  map_add' := by
    intro u v
    funext p
    simp only [PiLp.add_apply, Pi.add_apply]
    ring
  map_smul' := by
    intro c u
    funext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    ring

theorem JA_apply (u : EuclideanSpace ℝ (Fin 3)) (p : Bool × Bool) :
    JA u p = u 0 + u 1 * fA p + u 2 * gA p := rfl

def Asub : Subalgebra ℝ ((Bool × Bool) → ℝ) where
  carrier := {h | ∀ a b c, h (a, b) = h (a, c)}
  mul_mem' := by
    intro x y hx hy a b c
    simp only [Pi.mul_apply]
    rw [hx a b c, hy a b c]
  one_mem' := by
    intro a b c
    rfl
  add_mem' := by
    intro x y hx hy a b c
    simp only [Pi.add_apply]
    rw [hx a b c, hy a b c]
  zero_mem' := by
    intro a b c
    rfl
  algebraMap_mem' := by
    intro r a b c
    rfl

end OMA.P_mo_440201

open OMA.P_mo_440201 in
theorem OMA.solution : type_of% @OMA.S_mo_440201.main := by
  refine ⟨?_, ?_⟩
  · intro 𝕜 X E _ _ _ _ J hJ
    obtain ⟨_, _, x₀, k, hk, _⟩ := hJ
    have h1 : (1 : X → 𝕜) ∈ LinearMap.range J := ⟨k, hk⟩
    refine ⟨fun S => part_a _ h1 S, ?_, ?_⟩
    · ext A
      constructor
      · intro hA
        refine ⟨(A : Set (X → 𝕜)), ?_, (Algebra.adjoin_eq A).symm⟩
        rw [← part_a _ h1, Algebra.adjoin_eq]
        exact hA
      · rintro ⟨S, hS, rfl⟩
        exact (part_a _ h1 S).mpr hS
    · refine ⟨multAlg (LinearMap.range J), ?_, fun f => Iff.rfl⟩
      intro f hf
      have := hf 1 h1
      simpa using this
  · refine ⟨JA, ⟨?_, ?_, ?_⟩, Asub, ?_, fA, ?_, ?_⟩
    · intro u v huv
      have e1 := congrFun huv (true, true)
      have e2 := congrFun huv (false, true)
      have e3 := congrFun huv (true, false)
      simp only [JA_apply, fA, gA] at e1 e2 e3
      norm_num at e1 e2 e3
      ext i
      fin_cases i
      · simpa using e1
      · simp
        linarith
      · simp
        linarith
    · intro x
      exact ((LinearMap.proj x).comp JA).continuous_of_finiteDimensional
    · refine ⟨(true, true), EuclideanSpace.single 0 1, ?_, ?_⟩
      · funext p
        simp [JA_apply, fA, gA]
      · intro u
        rw [EuclideanSpace.inner_single_left]
        simp [JA_apply, fA, gA]
    · intro h hh
      refine ⟨EuclideanSpace.single 0 (h (true, true)) +
        EuclideanSpace.single 1 (h (false, true) - h (true, true)), ?_⟩
      funext p
      obtain ⟨a, b⟩ := p
      rw [hh a b true]
      cases a <;> simp [JA_apply, fA, gA]
    · intro a b c
      rfl
    · intro hM
      obtain ⟨u, hu⟩ := hM gA ⟨EuclideanSpace.single 2 1, by
        funext p
        simp [JA_apply, fA, gA]⟩
      have e1 := congrFun hu (true, true)
      have e2 := congrFun hu (false, true)
      have e3 := congrFun hu (true, false)
      have e4 := congrFun hu (false, false)
      simp [JA_apply, fA, gA] at e1 e2 e3 e4
      linarith
