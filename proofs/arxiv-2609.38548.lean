import OMAStatements.S_arxiv_2609_38548
import Mathlib

open scoped TensorProduct

/-- Over a field every endomorphism has a generalized inverse. -/
theorem OMA.exists_pseudo_inv {V : Type*} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] V) :
    ∃ B : V →ₗ[ℂ] V, ∀ v, A (B (A v)) = A v := by
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨B, hB⟩ := LinearMap.exists_extend g
  refine ⟨B, fun v => ?_⟩
  have h1 : B (A v) = g (A.rangeRestrict v) := LinearMap.congr_fun hB (A.rangeRestrict v)
  have h2 : A.rangeRestrict (g (A.rangeRestrict v)) = A.rangeRestrict v :=
    LinearMap.congr_fun hg (A.rangeRestrict v)
  rw [h1]
  exact congrArg Subtype.val h2

/-- A tensor map with one zero factor vanishes. -/
theorem OMA.map_eq_zero_of_coord {ι : Type*} {V W : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (f : ∀ i, V i →ₗ[ℂ] W i) (i : ι) (hi : f i = 0) :
    PiTensorProduct.map f = 0 := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
  apply MultilinearMap.map_coord_zero _ i
  simp [hi]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38548.main := by
  intro ι _ V _ _ A
  classical
  have hcoord : ∀ i, OMA.S_arxiv_2609_38548.coordinate A i =
      PiTensorProduct.map (Function.update (fun j => LinearMap.id) i (A i)) := by
    intro i
    unfold OMA.S_arxiv_2609_38548.coordinate
    congr 1
  apply le_antisymm
  · intro t ht
    rw [LinearMap.mem_ker] at ht
    have ht' : ∀ i, PiTensorProduct.map (Function.update (fun j => LinearMap.id) i (A i)) t = 0 := by
      intro i
      rw [← hcoord]
      exact congrFun ht i
    choose B hB using fun i => OMA.exists_pseudo_inv (A i)
    let R : ∀ i, V i →ₗ[ℂ] V i := fun i => LinearMap.id - B i ∘ₗ A i
    have hR : ∀ i v, R i v ∈ LinearMap.ker (A i) := by
      intro i v
      simp [R, hB]
    have hE : ∀ i, PiTensorProduct.map
        (Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (R i)) t = t := by
      intro i
      have h1 : PiTensorProduct.map
          (Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (B i ∘ₗ A i)) t = 0 := by
        have hfun : Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (B i ∘ₗ A i) =
            fun j => Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (B i) j ∘ₗ
              Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (A i) j := by
          funext j
          by_cases h : j = i
          · subst h
            simp
          · simp [Function.update_of_ne h]
        rw [hfun, PiTensorProduct.map_comp, LinearMap.comp_apply, ht', map_zero]
      have h2 := PiTensorProduct.map_update_add
        (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) i (R i) (B i ∘ₗ A i)
      have h3 : R i + B i ∘ₗ A i = LinearMap.id := by
        simp [R]
      rw [h3, Function.update_eq_self, PiTensorProduct.map_id] at h2
      have h4 := congrArg (fun f => f t) h2
      simp only [LinearMap.id_apply, LinearMap.add_apply, h1, add_zero] at h4
      exact h4.symm
    have hS : ∀ s : Finset ι, PiTensorProduct.map
        (fun i => if i ∈ s then R i else (LinearMap.id : V i →ₗ[ℂ] V i)) t = t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hfun : (fun i => if i ∈ insert a s then R i else (LinearMap.id : V i →ₗ[ℂ] V i)) =
            fun i => Function.update (fun j => (LinearMap.id : V j →ₗ[ℂ] V j)) a (R a) i ∘ₗ
              (if i ∈ s then R i else (LinearMap.id : V i →ₗ[ℂ] V i)) := by
          funext i
          by_cases h : i = a
          · subst h
            simp [ha]
          · simp [h]
        rw [hfun, PiTensorProduct.map_comp, LinearMap.comp_apply, ih, hE]
    have hfin := hS Finset.univ
    simp only [Finset.mem_univ, if_true] at hfin
    let R' : ∀ i, V i →ₗ[ℂ] LinearMap.ker (A i) := fun i => (R i).codRestrict _ (hR i)
    have hRR : (fun i => R i) = fun i => (LinearMap.ker (A i)).subtype ∘ₗ R' i := by
      funext i
      ext v
      rfl
    refine ⟨PiTensorProduct.map R' t, ?_⟩
    rw [PiTensorProduct.mapIncl, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, ← hRR]
    exact hfin
  · rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    simp only [LinearMap.pi_apply, Pi.zero_apply]
    rw [hcoord, PiTensorProduct.mapIncl, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
      OMA.map_eq_zero_of_coord _ i, LinearMap.zero_apply]
    ext v
    simp
