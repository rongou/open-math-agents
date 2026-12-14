import OMAStatements.S_arxiv_2609_38548

open scoped TensorProduct

namespace OMA.S_arxiv_2609_38548

theorem exists_kernel_projection {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A : W →ₗ[ℂ] W) :
    ∃ (P : W →ₗ[ℂ] LinearMap.ker A) (B : W →ₗ[ℂ] W),
      (LinearMap.ker A).subtype.comp P + B.comp A = LinearMap.id := by
  obtain ⟨Q, hQ⟩ := (LinearMap.ker A).exists_isCompl
  let f := A.domRestrict Q
  have hf : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.mpr (LinearMap.injective_domRestrict_iff.mpr hQ.symm.disjoint)
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨(LinearMap.ker A).projectionOnto Q hQ, Q.subtype.comp g, LinearMap.ext ?_⟩
  intro x
  let q : Q := ⟨x - (LinearMap.ker A).projection Q hQ x,
    Submodule.sub_projection_mem hQ x⟩
  have hAx : A x = f q := by
    change A x = A (x - (LinearMap.ker A).projection Q hQ x)
    rw [map_sub, LinearMap.mem_ker.mp (Submodule.projection_apply_mem hQ x), sub_zero]
  have hgq : g (f q) = q := DFunLike.congr_fun hg q
  change (LinearMap.ker A).projection Q hQ x + (g (A x) : W) = x
  rw [hAx, hgq]
  change (LinearMap.ker A).projection Q hQ x +
    (x - (LinearMap.ker A).projection Q hQ x) = x
  rw [add_comm, sub_add_cancel]

section

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
variable (A B : ∀ i, V i →ₗ[ℂ] V i) (i : ι)

theorem coordinate_add :
    coordinate (fun j => A j + B j) i = coordinate A i + coordinate B i := by
  classical
  exact PiTensorProduct.map_update_add (fun _ => LinearMap.id) i (A i) (B i)

theorem coordinate_comp :
    coordinate (fun j => (B j).comp (A j)) i = (coordinate B i).comp (coordinate A i) := by
  classical
  unfold coordinate
  rw [← PiTensorProduct.map_comp]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

end

end OMA.S_arxiv_2609_38548

open OMA.S_arxiv_2609_38548

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38548.main := by
  intro ι _ V _ _ A
  classical
  apply le_antisymm
  · intro x hx
    choose P B hsplit using fun i => exists_kernel_projection (A i)
    let p : ∀ i, V i →ₗ[ℂ] V i := fun i => (LinearMap.ker (A i)).subtype.comp (P i)
    have hsum (i : ι) : coordinate p i + (coordinate B i).comp (coordinate A i) =
        LinearMap.id := by
      rw [← coordinate_comp, ← coordinate_add]
      change PiTensorProduct.map
        (Function.update (fun _ => LinearMap.id) i (p i + (B i).comp (A i))) = LinearMap.id
      rw [show p i + (B i).comp (A i) = LinearMap.id from hsplit i,
        Function.update_eq_self, PiTensorProduct.map_id]
    have hfixed (i : ι) : coordinate p i x = x := by
      have hzero : coordinate A i x = 0 := congrFun (LinearMap.mem_ker.mp hx) i
      have h := DFunLike.congr_fun (hsum i) x
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
        hzero, map_zero, add_zero] using h
    let identity : ∀ i, V i →ₗ[ℂ] V i := fun _ => LinearMap.id
    have hall (s : Finset ι) : PiTensorProduct.map (s.piecewise p identity) x = x := by
      induction s using Finset.induction_on with
      | empty => simp [identity]
      | insert i s hi ih =>
        have hfamily : (insert i s).piecewise p identity =
            fun j => (Function.update identity i (p i) j).comp (s.piecewise p identity j) := by
          funext j
          by_cases h : j = i
          · subst j
            simp [hi, identity]
          · simp [h, identity]
        rw [hfamily, PiTensorProduct.map_comp, LinearMap.comp_apply, ih]
        exact hfixed i
    have hp : PiTensorProduct.map p x = x := by
      simpa only [Finset.piecewise_univ] using hall Finset.univ
    refine ⟨PiTensorProduct.map P x, ?_⟩
    rw [PiTensorProduct.mapIncl, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    exact hp
  · rintro x ⟨y, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    have hz : (coordinate A i).comp
        (PiTensorProduct.mapIncl (fun j => LinearMap.ker (A j))) = 0 := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro v
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        PiTensorProduct.mapIncl, coordinate, PiTensorProduct.map_tprod, LinearMap.zero_apply]
      apply (PiTensorProduct.tprod ℂ).map_coord_zero i
      simpa only [Function.update_self, Submodule.subtype_apply] using
        LinearMap.mem_ker.mp (v i).property
    exact DFunLike.congr_fun hz y
